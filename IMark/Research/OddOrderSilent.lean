import IMark.Research.OddOrderRows
import IMark.Research.SparseProfile

/-!
# A gap between resets admits opposite legal predictions

At a start whose last guessed heap is a top cell A*r, launch
the two constant seeds 0 and 1. If the next k positions of the
progression have no reset, the two guesses still disagree at its
k-th position. This also handles the first step, where an odd
nonmultiple of three might still be part of the initial seed.
-/

namespace IMark.Long.OddOrder
open Tracks Sparse
variable {A x y j B a r n k c : Nat}

def Recurring (A x y : Nat) : Prop :=
  ∀ r, r%6 = 3 → ∃ i, Reset A x y (r+i*(x+y))

def Bounded (A x y : Nat) : Prop :=
  ∃ k, ∀ r, r%6 = 3 → ∃ i ≤ k, Reset A x y (r+i*(x+y))

def startAt (A y r : Nat) := A*r+1-A*y

namespace Pair

private theorem odd_one (g : Pair A x y j) (p : Prior A x y B)
    (ha : A*y ≤ a) (large : B ≤ n) (odd : ¬2 ∣ n) (unit : ¬3 ∣ n) :
    guess (A*x) (A*y) a 1 (A*n) ≠ 0 := by
  by_cases l : a+A*y ≤ A*n
  · have f := (guess_legal g.same.pos g.same.lt ha (by decide : 1 ≤ 1)).1
    intro hit
    exact odd (((g.update p f large l).mp hit).2.2.2.2 unit)
  rw [guess,ite_eq_right (by omega)]
  decide

private theorem carry_one (g : Pair A x y j) (p : Prior A x y B)
    (ha : A*y ≤ a) (late : a+A*y+A*y ≤ A*n)
    (large : B+2*y ≤ n) (row : n%6=3) (no : ¬ Jump A x y n)
    (old : guess (A*x) (A*y) a 1 (A*(n-(x+y))) ≠ 0) :
    guess (A*x) (A*y) a 1 (A*n) ≠ 0 := by
  have := g.facts
  have lt := g.same.lt
  have f := (guess_legal g.same.pos g.same.lt ha (by decide : 1 ≤ 1)).1
  intro hit
  obtain ⟨l,r,_⟩ := (g.update p f (by omega) (by omega)).mp hit
  apply no
  constructor
  · apply Classical.byContradiction
    intro free
    apply l
    apply (g.update (n := n-x) p f (by omega) (by rw [Nat.mul_sub_left_distrib];omega)).mpr
    exact ⟨g.odd_one p ha (by omega) (by omega) (by omega),
      by rwa [show n-x-y=n-(x+y) by omega],fun _ => free,fun e => by omega,fun _ => by omega⟩
  apply Classical.byContradiction
  intro free
  apply r
  apply (g.update (n := n-y) p f (by omega) (by rw [Nat.mul_sub_left_distrib];omega)).mpr
  exact ⟨by rwa [show n-y-x=n-(x+y) by omega],
    g.odd_one p ha (by omega) (by omega) (by omega),
    fun _ => free,fun e => by omega,fun _ => by omega⟩

theorem start (_g : Pair A x y j) (large : 2*y ≤ r) :
    A*y ≤ startAt A y r ∧ startAt A y r+A*y = A*r+1 := by
  have h := Nat.mul_le_mul_left A large
  rw [Nat.mul_left_comm A 2] at h
  unfold startAt
  omega

theorem gap (g : Pair A x y j) (p : Prior A x y B) (large : B+2*y ≤ r)
    (row : r%6 = 3) (no : ∀ i, 0 < i → i ≤ k → ¬ Reset A x y (r+i*(x+y))) :
    guess (A*x) (A*y) (startAt A y r) 0 (A*(r+k*(x+y))) = 0 ∧
    guess (A*x) (A*y) (startAt A y r) 1 (A*(r+k*(x+y))) ≠ 0 := by
  have := g.facts
  have lt := g.same.lt
  have pos := g.same.pos
  have ⟨ha,eq⟩ := g.start (r := r) (by omega)
  induction k with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero,guess,ite_eq_right (by omega),guess,ite_eq_right (by omega)]
    decide
  | succ k ih =>
    obtain ⟨yes,miss⟩ := ih (fun i l r => no i l (by omega))
    have clear := no (k+1) (by omega) (by omega)
    let n := r+(k+1)*(x+y)
    have e : n = r+k*(x+y)+(x+y) := by unfold n; rw [Nat.succ_mul, Nat.add_assoc]
    have div : 6 ∣ (k+1)*(x+y) := Nat.dvd_mul_left_of_dvd (by omega) _
    have row' : n%6=3 := by unfold n; omega
    have late : startAt A y r+A*y+A*y ≤ A*n := by
      have l := Nat.mul_le_mul_left A (show r+x+y ≤ n by omega)
      rw [Nat.mul_add,Nat.mul_add] at l
      omega
    have nz : ¬Z A x y (n/3) := fun z => clear (.inl z)
    have nj : ¬Jump A x y n := fun z => clear (.inr z)
    change guess _ _ _ _ (A*n) = 0 ∧ guess _ _ _ _ (A*n) ≠ 0
    constructor
    · have hf := (guess_legal g.same.pos g.same.lt ha (by decide : 0 ≤ 1)).1
      have b := Nat.mul_le_mul_left A (show r ≤ r+k*(x+y) by omega)
      have gate : 0 ∉ divValues (A*x) (A*y) (A*n) :=
        (g.gate p (by omega) (by omega)).mpr
          ⟨fun d => by omega,fun _ => nz,fun d => by omega⟩
      rw [e,Nat.mul_add A (r+k*(x+y)),Nat.mul_add A x y] at gate ⊢
      exact (step g.same.pos g.same.lt hf (by omega) yes).2.2.mpr gate
    exact g.carry_one p ha late (by omega) row' nj (by rwa [e,Nat.add_sub_cancel])

theorem needs_reset (g : Pair A x y j) (p : Prior A x y B) (large : B+2*y ≤ r)
    (row : r%6=3) (bound : LocalBound (A*x) (A*y) (startAt A y r) c) :
    ∃ i ≤ c, Reset A x y (r+i*(x+y)) := by
  apply Classical.byContradiction
  intro no
  have ⟨z,q⟩ := g.gap (k := c) p large row (fun i _ l v => no ⟨i,l,v⟩)
  have ⟨a,eq⟩ := g.start (r := r) (by omega)
  have d : startAt A y r + c ≤ A*(r+c*(x+y)) := by
    have h := g.facts
    have e := Nat.le_mul_of_pos_right c (Nat.mul_pos g.size (show 0 < x+y by omega))
    have pos := g.same.pos
    have lt := g.same.lt
    rw [Nat.mul_add, Nat.mul_left_comm A c]
    omega
  exact q ((bound _ _ (guess_legal g.same.pos g.same.lt a (by decide : 0 ≤ 1))
    (guess_legal g.same.pos g.same.lt a (by decide : 1 ≤ 1)) _ d).mp z)

end Pair
end IMark.Long.OddOrder
