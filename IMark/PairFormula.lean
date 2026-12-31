import IMark.Game

/-!
# An explicit solution of i-Mark({1,2},{2,3})

For a multiple m = 3t ≥ 13, remove all factors 2 and 3 from t.
Start with a bit indicating whether the remaining part is 5 or 11,
then toggle once per factor removed. The value is two plus that bit.
The verification below uses only the rules of the game.
-/

namespace IMark.Pair

/-- The value at zero is immaterial. Positive arguments shrink by at
least a factor of two at each recursive call. -/
def bit (t : Nat) : Bool :=
  if t = 0 then false
  else if 2 ∣ t then !bit (t / 2)
  else if 3 ∣ t then !bit (t / 3)
  else t == 5 || t == 11
termination_by t

theorem double {t : Nat} (ht : 0 < t) : bit (2 * t) = !bit t := by
  rw [bit, ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

theorem triple {t : Nat} (ht : 0 < t) : bit (3 * t) = !bit t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases he : 2 ∣ t
    · obtain ⟨q, rfl⟩ := he
      rw [Nat.mul_left_comm 3 2, double (by omega), double (by omega), ih q (by omega) (by omega)]
    · rw [bit, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      simp

/-- The full value, with the short irregular prefix written out. -/
def value (m : Nat) : Nat :=
  if m < 13 then [0,1,2,0,1,2,3,0,2,1,0,2,4][m]?.getD 0
  else if 3 ∣ m then if bit (m / 3) then 3 else 2
  else m % 3 - 1

/-- Legal heap sizes after a move. -/
def moves (m : Nat) : List Nat :=
  if m = 0 then [] else if m = 1 then [0]
  else (m - 1) :: (m - 2) :: divisions [2, 3] m

def options (m : Nat) : List Nat := (divisions [2, 3] m).map value

theorem options_eq (m : Nat) (hm : 0 < m) :
    options m = (if 2 ∣ m then [value (m / 2)] else []) ++
                (if 3 ∣ m then [value (m / 3)] else []) := by
  by_cases h2 : 2 ∣ m <;> by_cases h3 : 3 ∣ m <;>
    simp [options, divisions, h2, h3, hm]

theorem low {m : Nat} (hm : 13 ≤ m) (h : ¬ 3 ∣ m) : value m = m % 3 - 1 := by
  simp [value, h, show ¬ m < 13 by omega]

theorem high {m : Nat} (hm : 13 ≤ m) (h : 3 ∣ m) :
    value m = if bit (m / 3) then 3 else 2 := by
  simp [value, h, show ¬ m < 13 by omega]

theorem high_range {m : Nat} (hm : 13 ≤ m) (h : 3 ∣ m) :
    value m = 2 ∨ value m = 3 := by
  rw [high hm h]
  split <;> simp

private theorem minimum {xs : List Nat} {v : Nat} (h : v ∉ xs)
    (hl : ∀ i, i < v → i ∈ xs) : v = mex xs := by
  have h₁ : ¬ v < mex xs := fun hi => h (mem_of_lt_mex hi)
  have h₂ : ¬ mex xs < v := fun hi => mex_not_mem xs (hl _ hi)
  omega

private theorem large_multiple {m : Nat} (hm : 39 ≤ m) (h3 : 3 ∣ m) :
    value m = mex (value (m - 1) :: value (m - 2) :: options m) := by
  have hr := high_range (by omega) h3
  have hq : value (m / 3) ≤ 1 ∨ value (m / 3) = 5 - value m := by
    by_cases h9 : 3 ∣ m / 3
    · right
      rw [high (by omega) h9, high (by omega) h3]
      have he : bit (m / 3) = !bit (m / 3 / 3) := by
        have hh := triple (show 0 < m / 3 / 3 by omega)
        rwa [Nat.mul_div_cancel' h9] at hh
      rw [he]
      cases bit (m / 3 / 3) <;> decide
    · left
      rw [low (by omega) h9]
      omega
  rw [low (m := m - 1) (by omega) (by omega), low (m := m - 2) (by omega) (by omega),
    options_eq m (by omega), ite_eq_left h3]
  by_cases h2 : 2 ∣ m
  · have hh : value (m / 2) = 5 - value m := by
      rw [high (m := m / 2) (by omega) (by omega), high (by omega) h3]
      have he : bit (m / 3) = !bit (m / 2 / 3) := by
        have ht := double (show 0 < m / 2 / 3 by omega)
        rwa [show 2 * (m / 2 / 3) = m / 3 by omega] at ht
      rw [he]
      cases bit (m / 2 / 3) <;> decide
    rw [ite_eq_left h2]
    apply minimum <;> simp <;> intros <;> omega
  · have alone : value m = 2 ∨ value (m / 3) = 5 - value m := by
      by_cases h9 : 3 ∣ m / 3
      · right
        have := high_range (by omega) h9
        omega
      · left
        rw [high (by omega) h3, bit]
        simp [h9, show ¬ 2 ∣ m / 3 by omega, show m / 3 ≠ 0 by omega,
          show m / 3 ≠ 5 by omega, show m / 3 ≠ 11 by omega]
    rw [ite_eq_right h2]
    apply minimum <;> simp <;> intros <;> omega

private theorem large_other {m : Nat} (hm : 39 ≤ m) (h3 : ¬ 3 ∣ m) :
    value m = mex (value (m - 1) :: value (m - 2) :: options m) := by
  rw [low (by omega) h3, options_eq m (by omega), ite_eq_right h3]
  by_cases hr : m % 3 = 1
  · have hprev := high_range (m := m - 1) (by omega) (by omega)
    rw [low (m := m - 2) (by omega) (by omega)]
    by_cases h2 : 2 ∣ m
    · rw [ite_eq_left h2, low (m := m / 2) (by omega) (by omega)]
      apply minimum <;> simp <;> intros <;> omega
    · rw [ite_eq_right h2]
      apply minimum <;> simp <;> intros <;> omega
  · have hprev := high_range (m := m - 2) (by omega) (by omega)
    rw [low (m := m - 1) (by omega) (by omega)]
    by_cases h2 : 2 ∣ m
    · rw [ite_eq_left h2, low (m := m / 2) (by omega) (by omega)]
      apply minimum <;> simp <;> intros <;> omega
    · rw [ite_eq_right h2]
      apply minimum <;> simp <;> intros <;> omega

private theorem prefix_ok : ∀ m : Fin 39,
    value m.val = mex ((moves m.val).map value) := by decide +kernel

/-- The explicit formula satisfies the full Sprague–Grundy recurrence. -/
theorem value_eq (m : Nat) : value m = mex ((moves m).map value) := by
  by_cases h : m < 39
  · exact prefix_ok ⟨m, h⟩
  rw [moves, ite_eq_right (by omega), ite_eq_right (by omega), List.map_cons, List.map_cons]
  by_cases h3 : 3 ∣ m
  · exact large_multiple (by omega) h3
  · exact large_other (by omega) h3

private theorem lt_of_move {m q : Nat} (hq : q ∈ moves m) : q < m := by
  unfold moves at hq
  split at hq
  · simp at hq
  split at hq
  · simp at hq; omega
  simp only [List.mem_cons] at hq
  rcases hq with he | he | hd
  · omega
  · omega
  · obtain ⟨d, _, hlarge, hm, _, rfl⟩ := mem_divisions.mp hd
    exact Nat.div_lt_self hm hlarge

/-- Uniqueness rules out any spurious solution of the recurrence. -/
theorem formula {g : Nat → Nat} (hg : ∀ m, g m = mex ((moves m).map g)) :
    ∀ m, g m = value m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [hg m, value_eq m]
    exact congrArg mex (List.map_congr_left (fun q hq => ih q (lt_of_move hq)))

/-- In normal play, exactly these heaps have zero Grundy value. -/
theorem losing (m : Nat) : value m = 0 ↔ m = 0 ∨ m = 3 ∨ (7 ≤ m ∧ m % 3 = 1) := by
  by_cases hm : m < 13
  · have h : ∀ i : Fin 13, value i.val = 0 ↔
        i.val = 0 ∨ i.val = 3 ∨ (7 ≤ i.val ∧ i.val % 3 = 1) := by decide +kernel
    exact h ⟨m, hm⟩
  by_cases h3 : 3 ∣ m
  · have := high_range (by omega) h3
    omega
  rw [low (by omega) h3]
  omega

/-- Four is seen exactly once. -/
theorem unique_four (m : Nat) : value m = 4 ↔ m = 12 := by
  by_cases hm : m < 13
  · have h : ∀ i : Fin 13, value i.val = 4 ↔ i.val = 12 := by decide +kernel
    exact h ⟨m, hm⟩
  by_cases h3 : 3 ∣ m
  · have := high_range (by omega) h3
    omega
  rw [low (by omega) h3]
  omega

/-- A winning move in the single-heap game, if there is one. -/
def reply (m : Nat) : Option Nat := (moves m).find? (fun q => value q == 0)

theorem reply_sound {m q : Nat} (h : reply m = some q) :
    q ∈ moves m ∧ q < m ∧ value q = 0 := by
  unfold reply at h
  have hm := List.mem_of_find?_eq_some h
  have hz := List.find?_some h
  exact ⟨hm, lt_of_move hm, by simpa using hz⟩

theorem reply_none (m : Nat) : reply m = none ↔ value m = 0 := by
  rw [value_eq m, mex_eq_zero_iff]
  simp [reply, List.mem_map]

end IMark.Pair
