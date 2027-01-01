import IMark.Research.ThirdWeight
import IMark.Research.CongruenceDensity

/-!
# Four sufficient modular tests in either order, with no ratio restriction

The game has two distinct positive odd subtraction steps. In either
order x,y, require that x be divisible by three but not nine, and
that y satisfy one of the four modular tests relative to x. Then
the uniform bound is 5160uv(v-u), where u < v are the two steps.
The linear bounds from CongruenceDensity still apply in their range.
-/

namespace IMark.Long.Planes

variable {u v w r s z j : Nat}

private theorem disj_swap (a b c : Band) :
    a.disj (b.disj c) = b.disj (a.disj c) := by
  simp only [Band.disj,← Nat.or_assoc,← Nat.and_assoc]
  rw [Nat.or_comm a.yes b.yes,Nat.and_comm a.no b.no]

private theorem row_swap (p : Row) (j : Nat) : rows w r s p j = rows w s r p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have swap (b d : Row) : input w r s b d = input w s r b d := by
      funext i
      exact disj_swap _ _ _
    rw [rows,rows,ih]
    funext k i
    split
    · unfold refineRow; rw [swap]
    rfl

private theorem errors_swap (p : Row) (j : Nat) :
    errors w r s p j = errors w s r p j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext i
    rw [errors,errors,ih,row_swap (r := r) (s := s)]
    dsimp only [nextErrors]
    rw [Nat.or_comm (rotate w r _)]

theorem verified_swap (p : Row) (j : Nat) :
    verified w r s p j = verified w s r p j := by
  unfold verified
  rw [errors_swap]

namespace Triple

/-- Either the smaller or the larger step may play the role of x. -/
def Side (x y : Nat) : Prop :=
  x%2 = 1 ∧ 3 ∣ x ∧ ¬9 ∣ x ∧ admissible x y

def Pair (u v : Nat) : Prop := Side u v ∨ Side v u

private def Tested (u v : Nat) : Prop :=
  ∃ w z j, 0 < w ∧ 2 ∣ w ∧ 3 ∣ w ∧ ¬2 ∣ z ∧ ¬3 ∣ z ∧
    0 < j ∧ j ≤ 172 ∧ verified w ((z*u)%w) ((z*v)%w) (start w) j = true

private theorem Side.test (h : Side u v) : Tested u v := by
  obtain ⟨odd,du,unit,classes⟩ := h
  obtain ⟨z,od,un,norm⟩ := normalize odd du unit
  have e : (z*u)%432 = 3 := by omega
  rcases classes with a|a|a|a
  · refine ⟨432,z,80,by decide,by decide,by decide,od,un,by decide,by decide,?_⟩
    rw [e,transform e a]
    exact cert99
  · refine ⟨432,z,80,by decide,by decide,by decide,od,un,by decide,by decide,?_⟩
    rw [e,transform e a]
    exact cert387
  · refine ⟨1296,z,128,by decide,by decide,by decide,od,un,by decide,by decide,?_⟩
    rw [norm]
    have m : (z*v)%432 = 171 := transform e a
    have : (z*v)%1296 = 171 ∨ (z*v)%1296 = 603 ∨ (z*v)%1296 = 1035 := by omega
    rcases this with k|k|k
    · rw [k]; exact cert171
    · rw [k]; exact cert603
    rw [k]; exact cert1035
  refine ⟨1296,z,172,by decide,by decide,by decide,od,un,by decide,by decide,?_⟩
  rw [norm]
  have m : (z*v)%648 = 27 := transform (z := z) (by omega) a
  have : (z*v)%1296 = 27 ∨ (z*v)%1296 = 675 := by omega
  rcases this with k|k
  · rw [k]; exact cert27
  rw [k]; exact cert675

private theorem Pair.test (h : Pair u v) : Tested u v := by
  rcases h with a|a
  · exact a.test
  obtain ⟨w,z,j,hw,e,d,od,un,p,q,ok⟩ := a.test
  exact ⟨w,z,j,hw,e,d,od,un,p,q,by rw [verified_swap]; exact ok⟩

theorem Side.facts (h : Side u v) : v%4 = u%4 ∧ 9 ∣ v ∧ v%2 = 1 := by
  obtain ⟨odd,du,_,classes⟩ := h
  unfold admissible at classes
  omega

theorem Pair.same (h : Pair u v) (hu : 0 < u) (hv : u < v) :
    ThirdResidues.Same u v := by
  rcases h with a|a
  · obtain ⟨e,d,_⟩ := a.facts
    exact ⟨hu,hv,a.1,e,a.2.1,by omega⟩
  obtain ⟨e,d,o⟩ := a.facts
  exact ⟨hu,hv,o,e.symm,by omega,a.2.1⟩

theorem unrestricted (hu : 0 < u) (hv : u < v) (h : Pair u v) :
    PaperBound u v (516*ThirdResidues.cutoff u v) := by
  obtain ⟨w,z,j,hw,d₂,d₃,od,un,pos,cap,ok⟩ := h.test
  have cfg : Config u v w ((z*u)%w) ((z*v)%w) z :=
    ⟨hu,hv,hw,d₂,d₃,od,un,rfl,rfl⟩
  have base := start_cover cfg (fun _ l => ThirdResidues.parity (h.same hu hv) l)
  let L := ThirdResidues.cutoff u v
  have big : 5*v ≤ L := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hu)
  have sub : v ≤ L := by omega
  have total := bound cfg base (K := 3*L) (by change L+v ≤ 3*L; omega)
    (Nat.le_refl _) pos ok
  have le : j*(3*L) ≤ 516*L := by
    have t := Nat.mul_le_mul_right (3*L) cap
    omega
  change PaperBound u v (516*L)
  refine ⟨by omega,?_⟩
  intro a f g hf hg m late _
  exact total.tail hu hv hf hg (by omega)

end Triple
end IMark.Long.Planes
