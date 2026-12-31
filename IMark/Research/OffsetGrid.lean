import IMark.Research.Grid

/-!
# Offset quotient grids for the two step-five games

The nearest earlier multiple of a divisor on the same progression
gives a quotient at *every* starting point. The two projections commute.
We assign a weight to each heap using the first possible obstruction
coming from either projected heap.

Unbounded weights, arbitrarily deep offset grids and arbitrarily deep
grids of exact quotients are equivalent. This is a reduction. It leaves
open whether any of these conditions hold for the starred games.
-/

namespace IMark.Long.OffsetGrid

open Tracks

variable {u v n m t k c : Nat}

/-- Quotient of the last even number in the progression ending at `n`.
Truncation to zero handles progressions with no such nonnegative term. -/
def half (n : Nat) := (n - 5 * (n % 2)) / 2

/-- Analogous projection to a multiple of three. -/
def third (n : Nat) := (n - 5 * ((2 * n) % 3)) / 3

theorem half_lt (hn : 0 < n) : half n < n := by
  unfold half
  omega

theorem third_lt (hn : 0 < n) : third n < n := by
  unfold third
  omega

theorem half_exact (h : 2 ∣ n) : half n = n/2 := by
  unfold half
  omega

theorem third_exact (h : 3 ∣ n) : third n = n/3 := by
  unfold third
  omega

/-- Project an earlier divisible term to the corresponding progression. -/
theorem half_shift (he : m + t * 5 = n) (hd : 2 ∣ m) :
    m/2 + (t/2) * 5 = half n ∧ 2 * (t/2) + n%2 = t := by
  have hr : n%2 = t%2 := by
    rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add,
      Nat.mod_mod, Nat.mul_mod]
    simp
  unfold half
  omega

theorem third_shift (he : m + t * 5 = n) (hd : 3 ∣ m) :
    m/3 + (t/3) * 5 = third n ∧ 3 * (t/3) + (2*n)%3 = t := by
  have hr : (2*n)%3 = t%3 := by
    rw [← he, Nat.mul_add, Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hd 2),
      Nat.zero_add, Nat.mod_mod, Nat.mul_left_comm 2 t 5, Nat.mul_mod]
    simp
  unfold third
  omega

theorem commute (n : Nat) : half (third n) = third (half n) := by
  have h2 (a : Nat) (ha : 0 < half a) :
      2 * half a + 5 * (a%2) = a := by unfold half at *; omega
  have h3 (a : Nat) (ha : 0 < third a) :
      3 * third a + 5 * ((2*a)%3) = a := by unfold third at *; omega
  apply Nat.le_antisymm
  · by_cases h : 0 < half (third n)
    · have e₁ := h2 _ h
      have e₂ := h3 n (by omega)
      have e₃ := (half_shift (m := 6 * half (third n))
        (t := 3 * (third n % 2) + (2*n)%3) (n := n) (by omega) (by omega)).1
      have e₄ := (third_shift (m := (6 * half (third n))/2)
        e₃ (by omega)).1
      omega
    · omega
  · by_cases h : 0 < third (half n)
    · have e₁ := h3 _ h
      have e₂ := h2 n (by omega)
      have e₃ := (third_shift (m := 6 * third (half n))
        (t := 2 * ((2 * half n)%3) + n%2) (n := n) (by omega) (by omega)).1
      have e₄ := (half_shift (m := (6 * third (half n))/3)
        e₃ (by omega)).1
      omega
    · omega

/-- A zero stops the recursion. Otherwise the nearer of the two
projected obstructions controls the guaranteed zero-free distance. -/
def weight (u v n : Nat) : Nat :=
  if h : 0 < n ∧ value u v n ≠ 0 then
    1 + min (2 * weight u v (half n) + n%2)
      (3 * weight u v (third n) + (2*n)%3)
  else 0
termination_by n
decreasing_by
  · exact half_lt h.1
  · exact third_lt h.1

private theorem at_zero : value u v 0 = 0 := by
  rw [value_eq]
  have hn (a : Nat) : ¬(0 < a ∧ a = 0) := by omega
  simp [moves, IMark.moves, divisions, mex_eq_zero_iff, hn]

theorem weight_pos : 0 < weight u v n ↔ value u v n ≠ 0 := by
  rw [weight]
  split
  · rename_i h
    exact iff_of_true (by omega) h.2
  · rename_i h
    by_cases hn : n = 0
    · simp [hn, at_zero]
    · simp [show value u v n = 0 by omega]

theorem weight_eq (h : value u v n ≠ 0) :
    weight u v n = 1 + min (2 * weight u v (half n) + n%2)
      (3 * weight u v (third n) + (2*n)%3) := by
  have hn : 0 < n := by
    have hne : n ≠ 0 := by rintro rfl; exact h at_zero
    omega
  rw [weight, dite_eq_left ⟨hn, h⟩]

theorem weight_le (u v n : Nat) : weight u v n ≤ 3 * n := by
  suffices h : n = 0 ∧ weight u v n = 0 ∨ weight u v n + 1 ≤ 3*n by omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · left
      simp [hn, weight]
    right
    by_cases hp : 0 < weight u v n
    · have he := weight_eq (weight_pos.mp hp)
      have hi := ih (half n) (half_lt (by omega))
      unfold half at *
      omega
    · omega

private theorem gate_free_of_earlier
    (he : m + t * 5 = n) (hw : t + 1 < weight u v n)
    (ih : ∀ q, q < n → ∀ a s, a + s * 5 = q → s < weight u v q → value u v a ≠ 0) :
    0 ∉ divValues u v m := by
  have hn : 0 < n := by have := weight_le u v n; omega
  have h := weight_eq (weight_pos.mp (show 0 < weight u v n by omega))
  intro hg
  rcases gate_cases hg with ⟨hd, hz⟩ | ⟨hd, hz⟩
  · obtain ⟨he', ht⟩ := half_shift he hd
    exact ih _ (half_lt hn) _ _ he' (by omega) hz
  · obtain ⟨he', ht⟩ := third_shift he hd
    exact ih _ (third_lt hn) _ _ he' (by omega) hz

/-- Every one of the last `weight` terms on this progression is nonzero. -/
theorem excludes (hu : 0 < u) (hv : u < v) (h5 : u + v = 5) :
    ∀ n m t, m + t * 5 = n → t < weight u v n → value u v m ≠ 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m t
    induction t generalizing m with
    | zero =>
      simp only [Nat.zero_mul, Nat.add_zero]
      rintro rfl hw
      exact weight_pos.mp hw
    | succ t hit =>
      intro he hw hz
      have he' : m + (u+v) + t*5 = n := by omega
      apply hit _ he' (by omega)
      exact (real_step hu hv hz).2.2.mpr (gate_free_of_earlier he' hw ih)

theorem gate_free (hu : 0 < u) (hv : u < v) (h5 : u + v = 5)
    (he : m + t * 5 = n) (hw : t + 1 < weight u v n) :
    0 ∉ divValues u v m :=
  gate_free_of_earlier he hw (fun q _ => excludes hu hv h5 q)

theorem bound (hu : 0 < u) (hv : u < v) (h5 : u+v = 5)
    (hc : PaperBound u v c) (hw : t < weight u v n) (hl : t*5 + v ≤ n+1) :
    t*5 + v ≤ c := by
  let a := n - t*5
  have he : a + t*(u+v) = n := by unfold a; rw [h5]; omega
  rw [← h5]
  apply track_bound hu hv hc (n := a) (by rw [h5] at he; omega)
  · intro j hj hj'
    apply gate_free hu hv h5 (t := t-j) (n := n) _ (by omega)
    rw [← h5, Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hj']
    exact he
  · rw [he]
    exact weight_pos.mp (by omega)

/-- The tree represents a triangular grid because the projections commute. -/
def Clear (u v n : Nat) : Nat → Prop
  | 0 => value u v n ≠ 0
  | k+1 => value u v n ≠ 0 ∧ Clear u v (half n) k ∧ Clear u v (third n) k

theorem Clear.of_exact (hd : 6^k ∣ n) (h : Grid.Clear u v n k) :
    Clear u v n k := by
  induction k generalizing n with
  | zero => exact h.top
  | succ k ih =>
    obtain ⟨h6, h2, h3⟩ := Grid.divisibility hd
    rw [Clear, half_exact (by omega : 2 ∣ n), third_exact (by omega : 3 ∣ n)]
    exact ⟨h.top, ih h2 h.half, ih h3 h.third⟩

theorem Clear.lower (h : Clear u v n k) : Grid.radius k < weight u v n := by
  induction k generalizing n with
  | zero => exact weight_pos.mpr h
  | succ k ih =>
    rw [Clear] at h
    have h2 := ih h.2.1
    have h3 := ih h.2.2
    rw [Grid.radius, weight_eq h.1]
    omega

/-- Budget for reaching depth `k` in the worst case. -/
def budget : Nat → Nat
  | 0 => 0
  | k+1 => 3 * (budget k + 1)

theorem budget_eq (k : Nat) : 2 * budget k + 3 = 3^(k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [budget, Nat.pow_succ _ (k+1), ← ih]
    omega

theorem Clear.of_weight (hw : budget k < weight u v n) : Clear u v n k := by
  induction k generalizing n with
  | zero => exact weight_pos.mp hw
  | succ k ih =>
    have hn := weight_pos.mp (show 0 < weight u v n by omega)
    rw [weight_eq hn, budget] at hw
    exact ⟨hn, ih (by omega), ih (by omega)⟩

private theorem exact_step (hn : value u v n ≠ 0)
    (h2 : Grid.Clear u v (n/2) k) (h3 : Grid.Clear u v (n/3) k) :
    Grid.Clear u v n (k+1) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => simpa using hn
    | succ j =>
      simpa only [Nat.pow_zero, Nat.div_one, Nat.div_div_eq_div_mul, Nat.pow_succ,
        Nat.mul_comm (3^j) 3] using h3 0 j (by omega)
  | succ i =>
    simpa only [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2^i) 2,
      Nat.mul_assoc] using h2 i j (by omega)

/-- Moving `t` steps left costs at most `t` units of weight, if the
destination supports the desired exact grid. -/
theorem project (hu : 0 < u) (hv : u < v) (h5 : u + v = 5)
    (hd : 6^k ∣ m) (he : m + t * 5 = n)
    (hw : t + budget k < weight u v n) : Grid.Clear u v m k := by
  induction k generalizing n m t with
  | zero =>
    intro i j hij
    have h := excludes hu hv h5 n m t he (by omega)
    simpa [show i = 0 by omega, show j = 0 by omega] using h
  | succ k ih =>
    obtain ⟨h6, hd2, hd3⟩ := Grid.divisibility hd
    have hn := weight_pos.mp (show 0 < weight u v n by omega)
    refine exact_step (excludes hu hv h5 n m t he (by omega)) ?_ ?_
    · obtain ⟨he', ht⟩ := half_shift he (by omega)
      rw [weight_eq hn, budget] at hw
      exact ih hd2 he' (by omega)
    · obtain ⟨he', ht⟩ := third_shift he (by omega)
      rw [weight_eq hn, budget] at hw
      exact ih hd3 he' (by omega)

/-- There is a positive multiple of `6^k` among these `6^k` terms.
Choosing the residue recursively avoids modular inverses. -/
theorem round (hl : 5 * 6^k < n + 5) :
    ∃ m t, 0 < m ∧ 6^k ∣ m ∧ m + t * 5 = n ∧ t < 6^k := by
  induction k generalizing n with
  | zero =>
    rw [Nat.pow_zero] at hl
    exact ⟨n, 0, by omega, by simp, by simp, by decide⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hl ⊢
    let r := (6 - n % 6) % 6
    let q := (n - r*5)/6
    have hr : r < 6 := Nat.mod_lt _ (by decide)
    have he : q * 6 + r*5 = n := by
      have hp : 0 < 6^k := Nat.pow_pos (by decide)
      have hr' : r + n%6 = 0 ∨ r + n%6 = 6 := by unfold r; omega
      unfold q
      omega
    obtain ⟨m, t, hm, hd, hmt, ht⟩ := ih (n := q) (by omega)
    refine ⟨m*6, t*6+r, by omega, ?_, by omega, by omega⟩
    obtain ⟨a, ha⟩ := hd
    exact ⟨a, by rw [ha, Nat.mul_right_comm]⟩

/-- The projected weight cannot grow faster than linearly in the top.
Consequently a sufficiently large weight always permits rounding. -/
theorem exact_of_large (hu : 0 < u) (hv : u < v) (h5 : u + v = 5)
    (hw : 15 * 6^k + budget k < weight u v n) :
    ∃ m, 0 < m ∧ 6^k ∣ m ∧ Grid.Clear u v m k := by
  have hn := weight_le u v n
  obtain ⟨m, t, hm, hd, he, ht⟩ := round (k := k) (n := n) (by omega)
  exact ⟨m, hm, hd, project hu hv h5 hd he (by omega)⟩

/-- An explicit finite-depth transfer. The offset grid need not start
at a multiple of either divisor. -/
theorem exact_of_clear (hu : 0 < u) (hv : u < v) (h5 : u + v = 5)
    (h : Clear u v n (3*k+4)) :
    ∃ m, 0 < m ∧ 6^k ∣ m ∧ Grid.Clear u v m k := by
  have hs (j : Nat) : 15 * 6^j + budget j < Grid.radius (3*j+4) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ, budget, show 3*(j+1)+4 = 3*j+4+1+1+1 by omega,
        Grid.radius, Grid.radius, Grid.radius]
      omega
  exact exact_of_large hu hv h5 (Nat.lt_trans (hs k) h.lower)

def Deep (u v : Nat) : Prop := ∀ k, ∃ n, Clear u v n k

def Unbounded (u v : Nat) : Prop := ∀ b, ∃ n, b < weight u v n

theorem deep_iff_unbounded : Deep u v ↔ Unbounded u v := by
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := h k
    have hr : k ≤ Grid.radius k := by
      clear hn
      induction k with
      | zero => exact Nat.zero_le _
      | succ j ih => rw [Grid.radius]; omega
    exact ⟨n, Nat.lt_of_le_of_lt hr hn.lower⟩
  · intro h k
    obtain ⟨n, hn⟩ := h (budget k)
    exact ⟨n, Clear.of_weight hn⟩

theorem deep_iff_exact (hu : 0 < u) (hv : u < v) (h5 : u + v = 5) :
    Deep u v ↔ Grid.Deep u v := by
  constructor
  · intro h k
    obtain ⟨n, hn⟩ := h (3*k+4)
    exact exact_of_clear hu hv h5 hn
  · intro h k
    obtain ⟨n, _, hd, hn⟩ := h k
    exact ⟨n, Clear.of_exact hd hn⟩

theorem no_bound (hu : 0 < u) (hv : u < v) (h5 : u + v = 5)
    (h : Unbounded u v) : ¬ ∃ c, PaperBound u v c :=
  Grid.no_bound hu hv (h5.symm ▸ Grid.good_five)
    ((deep_iff_exact hu hv h5).mp (deep_iff_unbounded.mpr h))

end IMark.Long.OffsetGrid
