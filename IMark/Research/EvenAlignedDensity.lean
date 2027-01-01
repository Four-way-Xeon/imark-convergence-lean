import IMark.Research.EvenAligned
import IMark.Research.ParameterTiles

/-!
# Counting the even obstructions at all powers of two

Among the 144 pairs modulo 12 there are 108 with at least one
odd coordinate. Only four pairs of equal units escape the obstruction
after both steps are doubled. Each new common factor of two scales
the contribution of this layer by 1/4, giving 13/54 in total.
-/

namespace IMark.Long.EvenAligned

open ParameterTiles

variable {u v x y j k : Nat}

/-- The witnesses remain obstructed after further common scaling. -/
def Persistent (u v : Nat) := 2 ∣ u ∧ 2 ∣ v ∧
  ∀ a, 0 < a → ∀ c, ¬PaperBound (a*u) (a*v) c

private def First (u v : Nat) := Persistent u v ∧ ¬(4 ∣ u ∧ 4 ∣ v)

private theorem first (pos : 0 < x) (lt : x < y) (odd : ¬(2 ∣ x ∧ 2 ∣ y))
    (test : x%12 ≠ y%12 ∨ 3 ∣ x) : First (2*x) (2*y) := by
  refine ⟨⟨Nat.dvd_mul_right _ _,Nat.dvd_mul_right _ _,?_⟩,by omega⟩
  intro a ha c
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  have size : 0 < a*2 := by omega
  have scale : 2 ∣ a*2 := by omega
  by_cases mixed : (x+y)%2=1
  · exact EvenOrbit.mixed pos lt size scale mixed c
  have ox : x%2=1 := by omega
  by_cases sep : x%3 ≠ y%3
  · exact EvenScaleParity.no_bound pos lt size scale ox (by omega) sep c
  by_cases four : 4 ∣ x+y
  · exact no_bound pos lt size scale ox four c
  have six : 6 ∣ a*2*x+a*2*y := by
    rw [← Nat.mul_add]
    exact Nat.mul_dvd_mul scale (by omega : 3 ∣ x+y)
  exact SumSix.even_steps (Nat.mul_pos size pos) (Nat.mul_lt_mul_of_pos_left lt size)
    six (Nat.dvd_mul_right_of_dvd scale x) c

private def mark (t : Nat) : Bool :=
  let x := t/12+1
  let y := t%12+1
  decide (¬(2 ∣ x ∧ 2 ∣ y) ∧ (x%12 ≠ y%12 ∨ 3 ∣ x))

private def codes := (List.range 144).filter mark

private def pair (i j t : Nat) : Nat × Nat :=
  (2*(12*i+(t/12+1)),2*(12*j+(t%12+1)))

private def layer : Tile First 24 104 where
  block := fun i j => codes.map (pair i j)
  «length» := by
    intro i j
    rw [List.length_map]
    decide +kernel
  distinct := by
    intro i j
    have nd : codes.Nodup := List.nodup_range.filter _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ nd
    intro a b ne eq
    have l := congrArg Prod.fst eq
    have r := congrArg Prod.snd eq
    simp only [pair] at l r
    omega
  valid := by
    intro i j ij p hp
    obtain ⟨t,hit,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ht,yes⟩ := List.mem_filter.mp hit
    have := List.mem_range.mp ht
    simp only [mark,decide_eq_true_eq] at yes
    simp only [pair]
    exact ⟨by omega,by omega,by omega,by omega,first (by omega) (by omega) (by omega) (by omega)⟩

private def twice (p : Nat × Nat) : Nat × Nat := (2*p.1,2*p.2)

private theorem doubled (p : Persistent u v) : Persistent (2*u) (2*v) := by
  refine ⟨by omega,by omega,?_⟩
  intro a ha c
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  exact p.2.2 _ (by omega) c

def weight : Nat → Nat
  | 0 => 0
  | j+1 => 104*4^j+weight j

theorem weight_formula (j : Nat) : 3*weight j+104 = 104*4^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [weight,Nat.pow_succ];omega

private theorem square (j k : Nat) :
    4^j*(k*(k-1)) ≤ (2^j*k)*(2^j*k-1) := by
  have eq : 4^j*(k*(k-1)) = (2^j*k)*(2^j*(k-1)) := by
    rw [show (4:Nat)=2*2 by rfl,Nat.mul_pow]
    ac_rfl
  rw [eq]
  apply Nat.mul_le_mul_left
  rw [Nat.mul_sub,Nat.mul_one]
  have := Nat.pow_pos (n := j) (by decide : 0 < 2)
  omega

/-- An explicit supply through j common factors of two. Doubling
the older witnesses keeps them disjoint from the first layer. -/
theorem supply (j k : Nat) :
    ∃ ps : Pairs, ps.Nodup ∧ weight j*(k*(k-1)) ≤ 2*ps.length ∧
      ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (12*2^j)*k ∧ Persistent p.1 p.2 := by
  induction j with
  | zero => exact ⟨[],by simp,by simp [weight],by simp⟩
  | succ j ih =>
    obtain ⟨ps,nd,size,valid⟩ := ih
    let n := 2^j*k
    have width : 12*2^(j+1)*k = 24*n := by
      unfold n
      rw [Nat.pow_succ,show (24:Nat)=12*2 by rfl]
      ac_rfl
    refine ⟨layer.triangle n ++ ps.map twice,List.nodup_append.mpr ⟨layer.triangle_distinct n,?_,?_⟩,
      ?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ nd
      intro p q ne eq
      have l := congrArg Prod.fst eq
      have r := congrArg Prod.snd eq
      simp only [twice] at l r
      exact ne (Prod.ext (by omega) (by omega))
    · intro p hp q hq eq
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hq
      subst p
      have ⟨_,_,_,_,bad⟩ := layer.triangle_valid _ hp
      have ⟨_,_,_,eu,ev,_⟩ := valid _ ht
      exact bad (by simp only [twice];omega)
    · have fresh := layer.triangle_length n
      have lo := square j k
      rw [List.length_append,List.length_map,weight,Nat.add_mul,Nat.mul_assoc 104]
      unfold n at fresh ⊢
      omega
    intro p hp
    rw [width]
    rcases List.mem_append.mp hp with l | r
    · obtain ⟨a,b,c,d,_⟩ := layer.triangle_valid _ l
      exact ⟨a,b,c,d⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp r
    obtain ⟨a,b,c,d⟩ := valid _ hq
    rw [Nat.mul_assoc] at c
    simp only [twice]
    exact ⟨by omega,by omega,by unfold n;omega,doubled d⟩

private theorem enough (r s : Nat) (lt : r*54 < s*13) :
    ∃ j, r*((12*2^j)*(12*2^j)) < s*weight j := by
  let j := 13*s
  have large : 13*s < 4^j := by
    change j < 4^j
    clear_value j
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ];omega
  refine ⟨j,?_⟩
  have eq : (12*2^j)*(12*2^j) = 144*4^j := by
    rw [show (144:Nat)=12*12 by rfl,show (4:Nat)=2*2 by rfl,Nat.mul_pow]
    ac_rfl
  have gap := Nat.mul_le_mul_right (4^j) (show 54*r+1 ≤ 13*s by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc 13] at gap
  have wt := congrArg (s * ·) (weight_formula j)
  rw [Nat.mul_add,Nat.mul_left_comm s 3,Nat.mul_left_comm s 104] at wt
  rw [eq,Nat.mul_left_comm r 144]
  omega

/-- Relative to all pairs 0 < u < v < N, double-even obstructions
alone have lower proportion at least 13/54. -/
theorem density : Lower Persistent 13 54 := by
  intro r s lt
  obtain ⟨j,goal⟩ := enough r s lt
  exact lower_of_count (Nat.mul_pos (by decide : 0 < 12) (Nat.pow_pos (by decide : 0 < 2)))
    (a := weight j) (b := (12*2^j)*(12*2^j)) (fun _ _ h => h) (supply j) r s goal

end IMark.Long.EvenAligned
