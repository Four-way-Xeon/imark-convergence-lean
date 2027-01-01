import IMark.Research.ThirtyStepGrid

/-!
# Unconditional frequency of changes under translation by thirty

Count a change of the pair of indicators for scores zero and one
only once. In every aligned block of 1296 comparisons, either the
pair changes or there are at least 43 outcome changes on doubling
the block. To count changes on prefixes, reserve one change per
nonempty block. The two doubled blocks can use their excess to
pay for a missing change below. This avoids double counting.

All lengths count comparisons. The second heap in a comparison
is always thirty larger than the first.
-/

namespace IMark.Long.ThirtyStep

open Density Matching ThirtyPattern

variable {u v a b k n m i j l : Nat}

/-- Count once, including a change directly from zero to one. -/
def pairChange (u v n : Nat) :=
  if (value u v n = 0 ↔ value u v (n+30) = 0) ∧
      (value u v n = 1 ↔ value u v (n+30) = 1) then 0 else 1

def scoreChange (u v n : Nat) := if value u v n=value u v (n+30) then 0 else 1

private theorem comparisons (u v n : Nat) :
    defect u v 30 n ≤ pairChange u v n ∧ pairChange u v n ≤ scoreChange u v n := by
  unfold defect pairChange scoreChange
  split <;> split <;> split <;> grind

private theorem inside_total (f : Nat → Nat) (left : a ≤ b) (right : b+m ≤ a+n) :
    total f b m ≤ total f a n := by
  have split1 := total_add f a (b-a) (m+(a+n-b-m))
  rw [show b-a+(m+(a+n-b-m))=n by omega,show a+(b-a)=b by omega,
    total_add f b m] at split1
  omega

private theorem compare_total {f g : Nat → Nat} (le : ∀ n, f n ≤ g n) (a n : Nat) :
    total f a n ≤ total g a n := by
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (le _) (ih _)

private theorem repeat_at (free : total (pairChange u v) a 1296=0) (low : l < 2)
    (room : i ≤ 1325) :
    value u v (a+i%30) = l ↔ value u v (a+i) = l := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < 30
    · rw [Nat.mod_eq_of_lt small]
    have prev := ih (i-30) (by omega) (by omega)
    rw [show (i-30)%30=i%30 by omega] at prev
    have miss := inside_total (pairChange u v) (by omega : a ≤ a+(i-30))
      (by omega : a+(i-30)+1 ≤ a+1296)
    rw [free,total] at miss
    have off : pairChange u v (a+(i-30))=0 := by omega
    unfold pairChange at off
    split at off
    · rename_i same
      rw [show a+(i-30)+30=a+i by omega] at same
      rcases (by omega : l=0 ∨ l=1) with rfl|rfl
      · exact prev.trans same.1
      exact prev.trans same.2
    omega

/-- At an aligned base we can use the existing 480-heap joint
test directly. The rest of the interval follows by periodicity. -/
private theorem sparse (g : Row u v) (free : total (pairChange u v) (1296*k) 1296=0) :
    ∃ q, q<5 ∧ Shape u v (1296*k) (1296*k+1310) q := by
  have fixed : ∃ q, q<5 ∧ Matches u v k q := by
    apply Classical.byContradiction
    intro no
    have board : Board u v 2 k := by
      unfold Row at g
      refine ⟨by omega,by omega,by omega,.inr rfl,?_,?_⟩
      · intro l low t short
        change t < 480 at short
        exact repeat_at free low (by omega)
      intro q lo mat
      exact False.elim (no ⟨q,lo,mat⟩)
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Low.impossible14 board.satisfies
    exact Low.impossible23 board.satisfies
  obtain ⟨q,lo,mat⟩ := fixed
  let p := (q+5-k%5)%5
  have small : p<5 := Nat.mod_lt _ (by decide)
  refine ⟨p,small,fun x lb ub => ?_⟩
  let t := x-1296*k
  have link := (repeat_at free (l := 0) (i := t) (by decide) (by unfold t;omega)).symm
  rw [show 1296*k+t=x by unfold t;omega,mat _ (Nat.mod_lt _ (by decide)),
    pattern,ite_eq_left lo,
    show (t%30+6*q)%30=(x+6*p)%30 by unfold t p;omega] at link
  rw [pattern,ite_eq_left small]
  exact link

theorem block (g : Row u v) (k : Nat) :
    0 < total (pairChange u v) (1296*k) 1296 ∨
      43 ≤ total (defect u v 30) (2592*k) 2592 := by
  by_cases good : 0 < total (pairChange u v) (1296*k) 1296
  · exact .inl good
  obtain ⟨q,small,shape⟩ := sparse g (k := k) (by omega)
  have hits := defects (N := 43) g shape small (by omega)
  exact .inr (Nat.le_trans hits (inside_total _ (by omega) (by omega)))

private def cost (u v k : Nat) := total (pairChange u v) (1296*k) 1296

private def first (u v k : Nat) := min (cost u v k) 1
private def rest (u v k : Nat) := cost u v k - first u v k

private theorem pay (g : Row u v) (k : Nat) :
    1 ≤ first u v k + (rest u v (2*k) + rest u v (2*k+1)) := by
  rcases block g k with some|many
  · change 0 < cost u v k at some
    unfold first
    omega
  have low := Nat.le_trans many (compare_total (f := defect u v 30) (g := pairChange u v)
    (fun n => (comparisons u v n).1) _ _)
  rw [show 2592=1296+1296 by rfl,total_add] at low
  have high : 43 ≤ cost u v (2*k)+cost u v (2*k+1) := by
    unfold cost
    rwa [show 1296*(2*k)=2592*k by omega,show 1296*(2*k+1)=2592*k+1296 by omega]
  unfold rest first
  omega

private theorem ledger (u v k : Nat) :
    total (pairChange u v) 0 (1296*k) = total (first u v) 0 k + total (rest u v) 0 k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [Nat.mul_succ,total_add,Nat.zero_add,ih,total_add (first u v),total_add (rest u v),
      Nat.zero_add]
    have extra (f : Nat → Nat) : total f k 1=f k := by simp [total]
    rw [extra,extra]
    change _ + cost u v k = _
    unfold rest first
    omega

private theorem charged (g : Row u v) (k : Nat) :
    k ≤ total (first u v) 0 k + total (rest u v) 0 (2*k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have p := pay g k
    rw [Nat.mul_succ,total_add (first u v),total_add (rest u v),Nat.zero_add,Nat.zero_add]
    have small (f : Nat → Nat) (a) : total f a 1=f a := by simp [total]
    have twice (f : Nat → Nat) (a) : total f a 2=f a + f (a+1) := by simp [total]
    rw [small,twice]
    omega

/-- An unconditional lower bound on 30-shift changes in either
of the two low-score indicators, with each position counted once. -/
theorem prefix_pair (g : Row u v) (N : Nat) :
    N/2592 ≤ total (pairChange u v) 0 N := by
  let k := N/2592
  have main := charged g k
  have more : total (first u v) 0 k ≤ total (first u v) 0 (2*k) :=
    inside_total _ (by omega) (by omega)
  have room : 1296*(2*k) ≤ N := by unfold k;omega
  have up := inside_total (pairChange u v) (Nat.le_refl 0) (Nat.add_le_add_left room 0)
  rw [ledger] at up
  change k ≤ _
  omega

theorem prefix_score (g : Row u v) (N : Nat) :
    N/2592 ≤ total (scoreChange u v) 0 N :=
  Nat.le_trans (prefix_pair g N) (compare_total (fun n => (comparisons u v n).2) _ _)

/-- Unlike the prefix count, this relation can start arbitrarily
far out. The widths are exact multiples of the sampling stride. -/
theorem two_scales (g : Row u v) (A N : Nat) :
    43*N ≤ 43*total (pairChange u v) (1296*A) (1296*N)
      + total (defect u v 30) (2592*A) (2592*N) := by
  induction N with
  | zero => omega
  | succ N ih =>
    have link := block g (A+N)
    rw [Nat.mul_succ 1296,Nat.mul_succ 2592,total_add (pairChange u v),
      total_add (defect u v 30),← Nat.mul_add 1296 A N,← Nat.mul_add 2592 A N]
    omega

/-- Arbitrary starts and lengths cost at most 1295 positions
when aligning the beginning of the smaller interval. -/
theorem interval (g : Row u v) (A N : Nat) :
    43*((N-1295)/1296) ≤ 43*total (pairChange u v) A N +
      total (defect u v 30) (2*A) (2*N) := by
  by_cases short : N < 1295
  · omega
  let a := (A+1295)/1296
  let k := (N-1295)/1296
  have lo : A ≤ 1296*a := by unfold a;omega
  have hi : 1296*a+1296*k ≤ A+N := by unfold a k;omega
  have low := inside_total (pairChange u v) lo hi
  have high := inside_total (defect u v 30) (by omega : 2*A ≤ 2592*a)
    (by omega : 2592*a+2592*k ≤ 2*A+2*N)
  have p := two_scales g a k
  change 43*k ≤ _
  omega

end IMark.Long.ThirtyStep
