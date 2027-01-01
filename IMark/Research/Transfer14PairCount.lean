import IMark.Research.Transfer14PairTest
import IMark.Research.Transfer14ShapeScale

/-!
# Counting losing multiples of twelve without a convergence hypothesis

A dry interval at indices i forces a whole progression of losing
samples on each of its projections by two and three. Charge the
interiors of all dry runs to the projected hits and their ends to
the original hits. The result is a finite inequality on every
interval and a lower bound of floor(N/128) on the first N samples.
-/

namespace IMark.Long.Train.Twelve.PairTest

open Density Scale

variable {A B N d k : Nat}

/-- Hits in the projected interval, counted at the original indices.
The divisibility check ensures each projected index is used only once. -/
def project (d i : Nat) := if d ∣ i then mark 2 3 (12*(i/d)) else 0

/-- The two progressions have step five in the projected coordinates.
They share the same parameter x in the displayed short interval. -/
theorem projections (hw : A+15*k+97 ≤ B) (dry : Dry A B) :
    ∃ x, A+46 ≤ x ∧ x ≤ A+60 ∧ 3 ∣ x ∧ ∀ j, j < k →
      project 2 (x+2+5*(x%2)+10*j) = 1 ∧ project 3 (x+3+15*j) = 1 := by
  obtain ⟨x,l,u,q,rows⟩ := rows_of_dry hw dry
  refine ⟨x,l,u,q,?_⟩
  intro j hj
  have a := (rows (x%2+2*j) (by omega)).2.2.1
  have b := (rows (2*j) (by omega)).2.1
  constructor
  · rw [project,ite_eq_left (by omega),mark_iff,
      show 12*((x+2+5*(x%2)+10*j)/2) = 6*x+30*(x%2+2*j)+12 by omega]
    exact a
  rw [project,ite_eq_left (by omega),mark_iff,
    show 12*((x+3+15*j)/3) = 4*x+30*(2*j)+12 by omega]
  exact b

private theorem progression {x s : Nat} {f : Nat → Nat} (hs : 0 < s) (l : A ≤ x)
    (u : x+s*k ≤ A+N) (hits : ∀ i, i < k → f (x+s*i) = 1) :
    k ≤ total f A N := by
  induction k generalizing N with
  | zero => omega
  | succ k ih =>
    have prev := ih (N := x+s*k-A) (by omega) (fun i hi => hits i (by omega))
    rw [Nat.mul_succ] at u
    have cut := total_add f A (x+s*k-A) (N-(x+s*k-A)-1+1)
    rw [show x+s*k-A+(N-(x+s*k-A)-1+1) = N by omega,
      Nat.add_sub_of_le (by omega : A ≤ x+s*k),total,hits k (by omega)] at cut
    omega

theorem projected_count (div : d = 2 ∨ d = 3)
    (dry : ∀ i, A ≤ i → i < A+N → value 2 3 (12*i) ≠ 0) :
    N ≤ 15*total (project d) A N + 112 := by
  by_cases small : N < 98
  · omega
  let k := (N-98)/15
  have width : A+15*k+97 ≤ A+N-1 := by unfold k; omega
  obtain ⟨x,l,u,_,hits⟩ := projections width (fun i lo hi => dry i lo (by omega))
  have many : k ≤ total (project d) A N := by
    rcases div with rfl|rfl
    · exact progression (x := x+2+5*(x%2)) (s := 10) (by decide)
        (by omega) (by omega) (fun i h => (hits i h).1)
    exact progression (x := x+3) (s := 15) (by decide)
      (by omega) (by omega) (fun i h => (hits i h).2)
  unfold k at *
  omega

/-- A two-scale inequality on an arbitrary interval. -/
theorem cover (div : d = 2 ∨ d = 3) (A N : Nat) :
    N ≤ 113*samples A N + 15*total (project d) A N + 112 := by
  induction N using Nat.strongRecOn generalizing A with
  | ind N ih =>
    by_cases hit : ∃ i, A ≤ i ∧ i < A+N ∧ value 2 3 (12*i) = 0
    · obtain ⟨i,l,u,z⟩ := hit
      let a := i-A
      let b := A+N-i-1
      have cut : N = a+(b+1) ∧ A+a = i := by unfold a b; omega
      have left := ih a (by omega) A
      have right := ih b (by omega) (i+1)
      have decomp (f : Nat → Nat) :
          total f A N = total f A a + (f i + total f (i+1) b) := by
        rw [cut.1,total_add,cut.2,total]
      unfold samples at left right ⊢
      rw [decomp,decomp (project d),mark_iff.mpr z]
      omega
    have := projected_count (A := A) (N := N) div (fun i l u z => hit ⟨i,l,u,z⟩)
    omega

private theorem last (f : Nat → Nat) (N : Nat) :
    total f 1 (N+1) = total f 1 N + f (N+1) := by
  rw [total_add,total,total,Nat.add_zero,Nat.add_comm 1 N]

theorem projection_prefix (div : d = 2 ∨ d = 3) (N : Nat) :
    total (project d) 1 N = samples 1 (N/d) := by
  unfold samples
  induction N with
  | zero => simp [total]
  | succ N ih =>
    rw [last,ih,project]
    split
    · have e : (N+1)/d = N/d+1 := by rcases div with rfl|rfl <;> omega
      rw [e,last]
    have e : (N+1)/d = N/d := by rcases div with rfl|rfl <;> omega
    rw [e,Nat.add_zero]

/-- Two aligned dry intervals cannot both be long. The original
interval has width at most 55 for d=2, and at most 37 for d=3. -/
theorem separate (div : d = 2 ∨ d = 3) (base : Dry A B)
    (scaled : Dry (d*A) (d*B)) : d*B < d*A+112 := by
  by_cases small : d*B < d*A+112
  · exact small
  obtain ⟨x,l,u,_,hits⟩ := projections (k := 1) (by omega) scaled
  obtain ⟨two,three⟩ := hits 0 (by decide)
  rcases div with rfl|rfl
  · rw [project,ite_eq_left (by omega),mark_iff] at two
    exact (base _ (by omega) (by omega) two).elim
  rw [project,ite_eq_left (by omega),mark_iff] at three
  exact (base _ (by omega) (by omega) three).elim

/-- At least floor(N/128) losing samples among 12, 24, ..., 12N.
This bound is unconditional and excludes the zero heap. -/
theorem prefix_count (N : Nat) : N/128 ≤ samples 1 N := by
  have h := cover (d := 3) (by decide) 1 N
  rw [projection_prefix (by decide)] at h
  have inc : samples 1 (N/3) ≤ samples 1 N := by
    unfold samples
    have e := total_add (fun i => mark 2 3 (12*i)) 1 (N/3) (N-N/3)
    rw [show N/3+(N-N/3) = N by omega] at e
    omega
  omega

end IMark.Long.Train.Twelve.PairTest
