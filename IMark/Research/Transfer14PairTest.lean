import IMark.Research.Transfer14PairTestBook
import IMark.Research.Transfer14PairTestModel
import IMark.Research.Transfer14Shape

/-!
# Characterizing long gaps on the multiples of twelve

In the (2,3) game, there are arbitrarily long runs of nonzero values at
12i if and only if the following four positions are simultaneously
losing for every j in an arbitrarily long interval starting at zero,
for a suitable common multiple x of three.

* 4x + 30j + 1 and 4x + 30j + 12
* 6x + 30j + 12 and 6x + 30j + 25

The equivalence does not assert that either phenomenon occurs.
Both conversions have explicit finite lengths.
-/

namespace IMark.Long.Train.Twelve.PairTest

open Tracks

variable {A B x r k n : Nat}

/-- Each step asks only for zeros on four specified progressions. -/
def Rows (x n : Nat) : Prop :=
  ∀ j, j < n →
    value 2 3 (4*x+30*j+1) = 0 ∧ value 2 3 (4*x+30*j+12) = 0 ∧
    value 2 3 (6*x+30*j+12) = 0 ∧ value 2 3 (6*x+30*j+25) = 0

def Run (x k : Nat) : Prop := ∀ j, j < k → Group (x+15*j)

/-- At a multiple of three inside a dry interval, align the origin
modulo five with the missing pair from the transported test. -/
theorem group_of_dry (dry : Dry A B) (miss : Miss (A+39) (B-40) r)
    (l : A+46 ≤ x) (u : x+52 ≤ B) (div : 3 ∣ x) (phase : x%5 = r%5) : Group x := by
  let b := (x-12)/18
  let q := (x-12)%18/3
  have hq : q < 6 := by unfold q; omega
  have eq : x = 18*b+(3*q+12) := by unfold b q; omega
  have local_dry : Dry (18*b+1) (18*b+42) := fun i a c => dry i (by omega) (by omega)
  have m : Missing b (3*q+12) := by
    intro t a c f
    exact miss (18*b+t) (by omega) (by omega) (by unfold flank at *; omega)
  apply Classical.byContradiction
  intro bad
  rw [eq] at bad
  have fault : Bad b q := by
    rw [Bad,ite_eq_left hq]
    exact ⟨local_dry,m,bad⟩
  exact impossible (models (by omega) fault)

/-- Two successive groups give 26 consecutive nonzero samples. -/
theorem two_groups (div : 3 ∣ x) (a : Group x) (b : Group (x+15)) :
    Dry (x+2) (x+27) := by
  let m := x/18
  let q := (x%18)/3
  have hq : q < 6 := by unfold q; omega
  have eq : x = 18*m+3*q := by unfold m q; omega
  apply Classical.byContradiction
  intro bad
  rw [eq] at a b bad
  have fault : Bad m (q+6) := by
    rw [Bad,ite_eq_right (by omega),Nat.add_sub_cancel]
    exact ⟨a,b,bad⟩
  exact impossible (models (by omega) fault)

theorem run_of_dry (hw : A+15*k+97 ≤ B) (dry : Dry A B) :
    ∃ x, A+46 ≤ x ∧ x ≤ A+60 ∧ 3 ∣ x ∧ Run x k := by
  obtain ⟨r,_,m⟩ := dry_pair (by omega) dry
  let a := (A+48)/3
  let x := 3*(a+((2*r+5-a%5)%5))
  have l : A+46 ≤ x ∧ x ≤ A+60 ∧ 3 ∣ x ∧ x%5 = r%5 := by unfold x a; omega
  refine ⟨x,l.1,l.2.1,l.2.2.1,?_⟩
  intro j hj
  exact group_of_dry dry m (by omega) (by omega) (by omega) (by omega)

theorem dry_of_run (div : 3 ∣ x) (run : Run x (k+2)) :
    Dry (x+2) (x+15*k+27) := by
  induction k with
  | zero =>
    have a := run 0 (by decide)
    have b := run 1 (by decide)
    simpa using two_groups div (by simpa using a) (by simpa using b)
  | succ k ih =>
    have prev := ih (fun j hj => run j (by omega))
    let y := x+15*(k+1)
    have last := two_groups (x := y) (by unfold y; omega) (run _ (by omega))
      (by rw [show y+15 = x+15*(k+2) by unfold y; omega]; exact run _ (by omega))
    intro i l u
    by_cases hi : i ≤ x+15*k+27
    · exact prev i l hi
    exact last i (by unfold y; omega) (by unfold y; omega)

theorem Run.rows (h : Run x k) : Rows x (2*k) := by
  intro j hj
  have a := h (j/2) (by omega)
  have b := h (j/3) (by omega)
  have z₁ := a (2*(j%2)) (by omega)
  have z₂ := a (2*(j%2)+1) (by omega)
  have z₃ := b (4+2*(j%3)) (by omega)
  have z₄ := b (4+2*(j%3)+1) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · rw [show 4*x+30*j+1 = position (x+15*(j/2)) (2*(j%2)) by
      unfold position four; rw [ite_eq_left (by omega),ite_eq_left (by omega)]; omega]
    exact z₁
  · rw [show 4*x+30*j+12 = position (x+15*(j/2)) (2*(j%2)+1) by
      unfold position four; rw [ite_eq_left (by omega),ite_eq_right (by omega)]; omega]
    exact z₂
  · rw [show 6*x+30*j+12 = position (x+15*(j/3)) (4+2*(j%3)) by
      unfold position six; rw [ite_eq_right (by omega),ite_eq_left (by omega)]; omega]
    exact z₃
  · rw [show 6*x+30*j+25 = position (x+15*(j/3)) (4+2*(j%3)+1) by
      unfold position six; rw [ite_eq_right (by omega),ite_eq_right (by omega)]; omega]
    exact z₄

theorem Rows.run (h : Rows x (3*k)) : Run x k := by
  intro j hj i hi
  unfold position
  split
  · have pair := h (2*j+i/2) (by omega)
    unfold four
    split
    · rw [show 4*(x+15*j)+(30*(i/2)+1) = 4*x+30*(2*j+i/2)+1 by omega]
      exact pair.1
    rw [show 4*(x+15*j)+(30*(i/2)+12) = 4*x+30*(2*j+i/2)+12 by omega]
    exact pair.2.1
  have pair := h (3*j+(i-4)/2) (by omega)
  unfold six
  split
  · rw [show 6*(x+15*j)+(30*((i-4)/2)+12) = 6*x+30*(3*j+(i-4)/2)+12 by omega]
    exact pair.2.2.1
  rw [show 6*(x+15*j)+(30*((i-4)/2)+25) = 6*x+30*(3*j+(i-4)/2)+25 by omega]
  exact pair.2.2.2

theorem rows_of_dry (hw : A+15*k+97 ≤ B) (dry : Dry A B) :
    ∃ x, A+46 ≤ x ∧ x ≤ A+60 ∧ 3 ∣ x ∧ Rows x (2*k) := by
  obtain ⟨x,l,u,d,h⟩ := run_of_dry hw dry
  exact ⟨x,l,u,d,h.rows⟩

theorem dry_of_rows (div : 3 ∣ x) (h : Rows x (3*(k+2))) :
    Dry (x+2) (x+15*k+27) :=
  dry_of_run div h.run

def Long : Prop := ∀ n, ∃ x, 3 ∣ x ∧ Rows x n

theorem long_iff : Long ↔ ∀ L, ∃ A, Dry A (A+L) := by
  constructor
  · intro h L
    obtain ⟨x,d,r⟩ := h (3*(L+2))
    have dry := dry_of_rows d r
    exact ⟨x+2,fun i a b => dry i a (by omega)⟩
  intro gaps n
  obtain ⟨A,dry⟩ := gaps (15*n+97)
  obtain ⟨x,_,_,d,r⟩ := rows_of_dry (k := n) (by omega) dry
  exact ⟨x,d,fun j hj => r j (by omega)⟩

theorem maximal (h : Long) : Density.Maximal 2 3 := Shape.maximal (long_iff.mp h)

theorem no_bound (h : Long) : ¬ ∃ c, PaperBound 2 3 c := Twelve.no_bound (long_iff.mp h)

end IMark.Long.Train.Twelve.PairTest
