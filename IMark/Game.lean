import Std

/-!
# A single subtraction and finitely many exact divisions

A game is specified by a subtraction size `s` and a list `D` of divisors.
Lists may contain duplicates. Illegal moves are discarded. All positions
and all indices in a trace are **absolute** heap sizes.
-/

namespace IMark

/-- Scan upwards for a missing value. Erasing the value just seen provides
a structural bound on the length of the scan. -/
private def scan (xs : List Nat) (start : Nat) : Nat → Nat
  | 0 => start
  | fuel + 1 =>
    if start ∈ xs then scan (xs.erase start) (start + 1) fuel else start

private theorem scan_spec (xs : List Nat) (start fuel : Nat) (h : xs.length ≤ fuel) :
    start ≤ scan xs start fuel ∧ scan xs start fuel ∉ xs ∧
    ∀ k, start ≤ k → k < scan xs start fuel → k ∈ xs := by
  induction fuel generalizing xs start with
  | zero =>
    have : xs = [] := by simpa using h
    subst xs
    simp [scan]
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i hm
      have hlen : (xs.erase start).length ≤ fuel := by
        rw [List.length_erase_of_mem hm]
        omega
      obtain ⟨lo, miss, prev⟩ := ih _ (start + 1) hlen
      refine ⟨by omega, ?_, ?_⟩
      · intro he
        apply miss
        exact (List.mem_erase_of_ne (by omega)).mpr he
      · intro k hk hk'
        by_cases heq : k = start
        · exact heq ▸ hm
        exact List.mem_of_mem_erase (prev k (by omega) hk')
    · rename_i hmiss
      exact ⟨Nat.le_refl _, hmiss, fun k hk hk' => by omega⟩

/-- The minimum excluded nonnegative integer. -/
def mex (xs : List Nat) : Nat := scan xs 0 xs.length

theorem mex_not_mem (xs : List Nat) : mex xs ∉ xs :=
  (scan_spec xs 0 xs.length (Nat.le_refl _)).2.1

theorem mem_of_lt_mex {xs : List Nat} {k : Nat} (h : k < mex xs) : k ∈ xs :=
  (scan_spec xs 0 xs.length (Nat.le_refl _)).2.2 k (Nat.zero_le _) h

theorem mex_eq_zero_iff (xs : List Nat) : mex xs = 0 ↔ 0 ∉ xs := by
  constructor
  · intro h
    simpa [h] using mex_not_mem xs
  · intro h
    apply Classical.byContradiction
    intro hn
    exact h (mem_of_lt_mex (by omega))

/-- All exact division moves from `m`. In particular, zero has no moves. -/
def divisions (D : List Nat) (m : Nat) : List Nat :=
  D.filterMap fun d =>
    if 1 < d ∧ 0 < m ∧ d ∣ m then some (m / d) else none

theorem mem_divisions {D : List Nat} {m q : Nat} :
    q ∈ divisions D m ↔ ∃ d ∈ D, 1 < d ∧ 0 < m ∧ d ∣ m ∧ m / d = q := by
  simp only [divisions, List.mem_filterMap]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  split <;> simp_all

/-- Legal follower heaps. -/
def moves (s : Nat) (D : List Nat) (m : Nat) : List Nat :=
  if 0 < s ∧ s ≤ m then (m - s) :: divisions D m else divisions D m

theorem move_lt {s m i : Nat} {D : List Nat} (h : i ∈ moves s D m) : i < m := by
  have div_lt : i ∈ divisions D m → i < m := by
    intro hi
    obtain ⟨d, _, hd, hp, _, rfl⟩ := mem_divisions.mp hi
    exact Nat.div_lt_self hp hd
  unfold moves at h
  split at h
  · rcases List.mem_cons.mp h with rfl | hi
    · omega
    · exact div_lt hi
  · exact div_lt h

private def readAt (a : Array Nat) (i : Nat) : Nat := a[i]?.getD 0

/-- Bottom-up evaluation of the heaps strictly below `n`. -/
def table (s : Nat) (D : List Nat) : Nat → Array Nat
  | 0 => #[]
  | n + 1 =>
    let a := table s D n
    a.push (mex ((moves s D n).map (readAt a)))

@[simp] theorem table_size (s : Nat) (D : List Nat) (n : Nat) :
    (table s D n).size = n := by
  induction n <;> simp_all [table]

/-- Actual Sprague–Grundy value. The table makes it executable. -/
def grundy (s : Nat) (D : List Nat) (m : Nat) : Nat :=
  readAt (table s D (m + 1)) m

private theorem table_read (s : Nat) (D : List Nat) {i n : Nat} (hi : i < n) :
    readAt (table s D n) i = grundy s D i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i = n
    · subst i
      rfl
    have hlt : i < n := by omega
    rw [← ih hlt]
    simp only [table, readAt, Array.getElem?_push, table_size, ite_eq_right h]

/-- The executable definition satisfies the mathematical recurrence on all
and only legal moves. No assumption about computed tables is needed. -/
theorem grundy_eq (s : Nat) (D : List Nat) (m : Nat) :
    grundy s D m = mex ((moves s D m).map (grundy s D)) := by
  have h : (moves s D m).map (readAt (table s D m)) =
      (moves s D m).map (grundy s D) := by
    apply List.map_congr_left
    intro i hi
    exact table_read s D (move_lt hi)
  rw [← h]
  unfold grundy
  simp only [table, readAt, Array.getElem?_push, table_size, ↓reduceIte, Option.getD_some]

/-- The true values of the division followers. -/
def divValues (s : Nat) (D : List Nat) (m : Nat) : List Nat :=
  (divisions D m).map (grundy s D)

/-- Above the initial block, guesses use their own subtraction follower
but the **true** division followers, as in Nivasch–Rubinstein §2. -/
def Follows (s : Nat) (D : List Nat) (start : Nat) (f : Nat → Nat) : Prop :=
  ∀ m, start + s ≤ m → f m = mex (f (m - s) :: divValues s D m)

theorem true_follows {s : Nat} (hs : 0 < s) (D : List Nat) (start : Nat) :
    Follows s D start (grundy s D) := by
  intro m hm
  rw [grundy_eq s D m]
  simp [moves, hs, show s ≤ m by omega, divValues]

/-- Uniform convergence with arbitrary natural-number guesses, even guesses
outside the authors' allowed seed range. -/
def ConvergesIn (s : Nat) (D : List Nat) (c : Nat) : Prop :=
  s ≤ c ∧ ∀ start f, Follows s D start f →
    ∀ m, start + c ≤ m → f m = grundy s D m

/-- Construct a total trace from an arbitrary assignment at the seed positions. -/
def guess (s : Nat) (D : List Nat) (start : Nat) (seed : Nat → Nat) (m : Nat) : Nat :=
  if 0 < s ∧ start + s ≤ m then
    mex (guess s D start seed (m - s) :: divValues s D m)
  else seed m
termination_by m

theorem guess_follows {s : Nat} (hs : 0 < s) (D : List Nat) (start : Nat)
    (seed : Nat → Nat) : Follows s D start (guess s D start seed) := by
  intro m hm
  rw [guess, ite_eq_left ⟨hs, hm⟩]

theorem guess_seed {s start m : Nat} (D : List Nat) (seed : Nat → Nat)
    (h : m < start + s) : guess s D start seed m = seed m := by
  rw [guess, ite_eq_right (by omega)]

end IMark
