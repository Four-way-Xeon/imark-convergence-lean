import IMark.Research.RayFifthExact

/-!
# The two subtraction pairs for every integer d>1 congruent to 1 mod 5

Reader-facing statements with the actual divisor and exponent as
parameters. Each game has the single exact division option d.
-/

namespace IMark.Driven.Fifth

open IMark.Long.Complexity

def row14 (z : Nat) (hz : 1 < z) : Rules :=
  ⟨[4,1],[z],4,by decide,by decide,by decide,by simp [hz]⟩

def row23 (z : Nat) (hz : 1 < z) : Rules :=
  ⟨[3,2],[z],3,by decide,by decide,by decide,by simp [hz]⟩

def Exact (R : Rules) (a T : Nat) :=
  (∀ f g, R.Legal a f → R.Legal a g → ∀ m, a+T ≤ m → f m=g m) ∧
  (∃ f g, R.Legal a f ∧ R.Legal a g ∧
    (∀ j, j < R.w → f (a+j) ≤ 2 ∧ g (a+j) ≤ 2) ∧
    f (a+T-1)=2 ∧ g (a+T-1)=3)

def Conclusion (R : Rules) (z r : Nat) :=
  Automatic z R.value ∧ R.Pointwise ∧ (¬∃ c, R.PaperBound c) ∧
  (∀ a f g, R.Legal a f → R.Legal a g →
    ∀ m, 14*max (z^3*r) (z*(a+R.w)) ≤ 5*m → f m=g m) ∧
  (∀ h, 3 ≤ h → Exact R (r*z^h-R.w)
      ((2*r-1)*(z^h+(z^h-z)/(z-1))+R.w+1))

private theorem result (t : Kind) (k : Nat) :
    Conclusion (game t k) (d t k) (u t) := by
  obtain ⟨aut,point,no⟩ := separation t k
  refine ⟨aut,point,no,fun _ _ _ hf hg _ => linear hf hg,?_⟩
  intro h hh
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  have e : Exact (game t k) (start t k i) (time t k i) := exact_time t k (by omega)
  rw [start,origin,Nat.mul_comm (width t k i),time_eq] at e
  exact e

private theorem forms {z : Nat} (pos : 1 < z) (h : z%5=1) :
    z=6 ∨ ∃ k, z=11+5*k := by
  by_cases eq : z=6
  · exact .inl eq
  exact .inr ⟨z/5-2,by omega⟩

theorem one_four (z : Nat) (pos : 1 < z) (h : z%5=1) :
    Conclusion (row14 z pos) z 1 := by
  rcases forms pos h with rfl|⟨k,rfl⟩
  · exact result 0 0
  exact result 1 k

theorem two_three (z : Nat) (pos : 1 < z) (h : z%5=1) :
    Conclusion (row23 z pos) z 2 := by
  rcases forms pos h with rfl|⟨k,rfl⟩
  · exact result 2 0
  exact result 3 k

end IMark.Driven.Fifth
