import IMark.Research.EvenAlignedDensity
import IMark.Research.ParameterDensity

/-!
# Combining the even obstruction with the other residue classes

The earlier residue test restricted to pairs with an odd coordinate
has period 36. These witnesses are disjoint from every doubled layer,
so their lower proportions can be added without any overlap estimate.
-/

namespace IMark.Long.EvenAligned

open ParameterTiles

/-- Add two disjoint supplies of witnesses using a common rational
threshold split in proportion to the two lower bounds. -/
theorem add_lower {P Q R : Nat → Nat → Prop} {a b c d : Nat}
    (pa : 0 < a) (pc : 0 < c) (left : Lower P a b) (right : Lower Q c d)
    (apart : ∀ u v, P u v → Q u v → False)
    (inl : ∀ u v, P u v → R u v) (inr : ∀ u v, Q u v → R u v) :
    Lower R (a*d+c*b) (b*d) := by
  intro r s gap
  let t := a*d+c*b
  have gl : r*(a*d)*b < s*t*a := by
    rw [show r*(a*d)*b = r*(b*d)*a by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right gap pa
  have gr : r*(c*b)*d < s*t*c := by
    rw [show r*(c*b)*d = r*(b*d)*c by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right gap pc
  obtain ⟨L,p⟩ := left _ _ gl
  obtain ⟨H,q⟩ := right _ _ gr
  refine ⟨L+H,fun N large => ?_⟩
  obtain ⟨xs,nx,sx,vx⟩ := p N (by omega)
  obtain ⟨ys,ny,sy,vy⟩ := q N (by omega)
  refine ⟨xs ++ ys,List.nodup_append.mpr ⟨nx,ny,?_⟩,?_,?_⟩
  · intro x hx y hy eq
    subst y
    exact apart _ _ (vx _ hx).2.2.2 (vy _ hy).2.2.2
  · have size := Nat.add_lt_add sx sy
    rw [← Nat.add_mul,← Nat.mul_add r,← Nat.mul_add (s*t),← Nat.mul_add 2] at size
    rw [List.length_append]
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    rw [Nat.mul_left_comm t r,Nat.mul_left_comm t s,← Nat.mul_assoc r,← Nat.mul_assoc s]
    exact size
  intro x hx
  rcases List.mem_append.mp hx with l|r
  · obtain ⟨i,j,k,m⟩ := vx _ l
    exact ⟨i,j,k,inl _ _ m⟩
  obtain ⟨i,j,k,m⟩ := vy _ r
  exact ⟨i,j,k,inr _ _ m⟩

def Other (u v : Nat) := ¬(2 ∣ u ∧ 2 ∣ v) ∧ Fails u v

/-- Any improved lower bound off the double-even square can replace
the one used below. -/
theorem add_others {c d : Nat} (pos : 0 < c) (supply : Lower Other c d) :
    Lower Fails (13*d+c*54) (54*d) := by
  apply add_lower (by decide : 0 < 13) pos density supply
  · exact fun _ _ p q => q.1 ⟨p.1,p.2.1⟩
  · intro u v p c
    simpa using p.2.2 1 (by decide) c
  exact fun _ _ q => q.2

private def tagged (u v : Nat) : Prop :=
  ¬(2 ∣ u ∧ 2 ∣ v) ∧
    (12 ∣ u+v ∨ (18 ∣ u+v ∧ ¬3 ∣ u) ∨
      (u%2=1 ∧ v%2=1 ∧ u%3 ≠ v%3 ∧
        (4 ∣ u+v ∨ 9 ∣ u+v ∨ 9 ∣ 3*u+v ∨ 9 ∣ u+3*v)) ∨
      (3 ∣ u ∧ 3 ∣ v ∧ (u+v)%2=1))

private instance (u v : Nat) : Decidable (tagged u v) := by unfold tagged;infer_instance

private theorem tagged_sound {u v : Nat} (hu : 0 < u) (hv : u < v) (e : tagged u v) :
    Other u v := by
  refine ⟨e.1,?_⟩
  apply ObstructionTiles.sound hu hv rfl rfl
  simp only [ObstructionTiles.excluded,Bool.or_eq_true,Bool.and_eq_true,
    beq_iff_eq,bne_iff_ne]
  unfold tagged at e
  omega

private def other_codes :=
  (List.range (36*36)).filter (fun t => decide (tagged (t/36+1) (t%36+1)))

set_option maxRecDepth 2800 in
private theorem other_count : other_codes.length = 234 := by decide +kernel

private def other_pair (i j t : Nat) : Nat × Nat :=
  (36*i+(t/36+1),36*j+(t%36+1))

private theorem translate {i j x y : Nat} (yes : tagged x y) :
    tagged (36*i+x) (36*j+y) := by
  obtain ⟨par,choice⟩ := yes
  refine ⟨by clear choice;omega,?_⟩
  rcases choice with twelve|⟨eighteen,unit⟩|⟨a,b,c,e⟩|⟨a,b,c⟩
  · exact .inl (by omega)
  · exact .inr (.inl ⟨by omega,by omega⟩)
  · refine .inr (.inr (.inl ⟨by omega,by omega,by omega,?_⟩))
    rcases e with e|e|e|e
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inr (by omega)))
  exact .inr (.inr (.inr ⟨by omega,by omega,by omega⟩))

/-- Old witnesses having an odd coordinate cannot be odd, equal modulo
four, and both divisible by three. Keep this exclusion when counting. -/
def Prior (u v : Nat) := Other u v ∧ ¬ (3 ∣ u ∧ 3 ∣ v ∧ u%4=v%4)

private theorem prior {u v : Nat} (hu : 0<u) (hv : u<v) (h : tagged u v) : Prior u v :=
  ⟨tagged_sound hu hv h,by unfold tagged at h;omega⟩

private def other_tile : Tile Prior 36 234 where
  block := fun i j => other_codes.map (other_pair i j)
  «length» := by intro i j;rw [List.length_map,other_count]
  distinct := by
    intro i j
    have nd : other_codes.Nodup := List.nodup_range.filter _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro a b ne eq
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    simp only [other_pair] at l r
    omega
  valid := by
    intro i j ij p hp
    obtain ⟨t,hit,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ht,yes⟩ := List.mem_filter.mp hit
    have := List.mem_range.mp ht
    simp only [decide_eq_true_eq] at yes
    simp only [other_pair]
    exact ⟨by omega,by omega,by omega,by omega,
      prior (by omega) (by omega) (translate yes)⟩

theorem prior_density : Lower Prior 13 72 :=
  other_tile.lower (by decide) (by intro r s lt;omega)

theorem other_density : Lower Other 13 72 := by
  intro r s lt
  obtain ⟨M,h⟩ := prior_density r s lt
  refine ⟨M,?_⟩
  intro N large
  obtain ⟨ps,nd,sz,valid⟩ := h N large
  refine ⟨ps,nd,sz,?_⟩
  intro p hp
  obtain ⟨a,b,c,d,_⟩ := valid p hp
  exact ⟨a,b,c,d⟩

theorem total : Lower Fails 91 216 := by
  intro r s lt
  exact add_others (by decide) other_density r s (by omega)

end IMark.Long.EvenAligned
