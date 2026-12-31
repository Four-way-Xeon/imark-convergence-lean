import IMark.Research.ForwardGrid

/-!
# The transient in the (2,3) game near a clear grid

The bit at a centre records whether the heap immediately to its left
is zero. It is invariant under exact thirds and cannot be true at both
a centre and its half. These relations suffice to determine the pattern
to the right, including the small number of possible exceptions.
-/

namespace IMark.Long.Grid

open Tracks

variable {n m k i : Nat}

/-- The bit at a grid point. -/
def leftBit (n : Nat) : Prop := value 2 3 (n-1) = 0

private theorem Aligned.left23 (h : Aligned 2 3 n (k+1)) :
    leftBit n ↔ value 2 3 (n-3) ≠ 0 := by
  have ha := h.aligned
  constructor
  · intro hz
    unfold leftBit at hz
    rw [show n-3 = n-1-2 by omega]
    exact sub_u_ne (by decide) (by omega) hz
  intro h₃
  have hz : value 2 3 (n-2) = 0 := by
    by_cases hz : value 2 3 (n-2) = 0
    · exact hz
    exact False.elim (h.no_gate (gate_of_ne (by decide) (by decide) (by omega) h.nonzero h₃ hz))
  have h₄ := sub_u_ne (by decide) (by omega) hz
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨by rwa [show n-1-3 = n-2-2 by omega], by rwa [show n-1-2 = n-3 by omega], ?_⟩
  intro g
  have := gate_dvd g
  omega

private theorem Aligned.two_of_left (h : Aligned 2 3 n (k+1)) (hz : leftBit n) :
    value 2 3 (n-2) = 0 := by
  have ha := h.aligned
  by_cases he : value 2 3 (n-2) = 0
  · exact he
  exact False.elim (h.no_gate (gate_of_ne (by decide) (by decide) (by omega)
    h.nonzero (h.left23.mp hz) he))

private theorem Aligned.five23 (h : Aligned 2 3 n (k+1)) :
    value 2 3 (n-5) ≠ 0 := by
  have ha := h.aligned
  intro hz
  have h₃ : value 2 3 (n-3) ≠ 0 := by
    rw [show n-3 = n-5+2 by omega]
    exact add_u_ne (by decide) hz
  have h₂ := h.two_of_left (h.left23.mpr h₃)
  apply sub_v_ne (by decide) (by omega) h₂
  rwa [show n-2-3 = n-5 by omega]

/-- A zero four places to the left would force zeros at offsets -8 and
-9. The latter is forbidden by the centre one third of the way down. -/
theorem Aligned.four23 (h : Aligned 2 3 n (k+2)) : value 2 3 (n-4) ≠ 0 := by
  have ha := h.aligned
  have hb := h.third.aligned
  intro z₄
  have h₂ : value 2 3 (n-2) ≠ 0 := by
    rw [show n-2 = n-4+2 by omega]
    exact add_u_ne (by decide) z₄
  have z₃ : value 2 3 (n-3) = 0 := by
    by_cases hz : value 2 3 (n-3) = 0
    · exact hz
    exact False.elim (h₂ (h.two_of_left (h.left23.mpr hz)))
  have h₇ : value 2 3 (n-7) ≠ 0 := by
    rw [show n-7 = n-4-3 by omega]
    exact sub_v_ne (by decide) (by omega) z₄
  have z₈ : value 2 3 (n-8) = 0 := by
    by_cases hz : value 2 3 (n-8) = 0
    · exact hz
    have := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h.five23
      (by rwa [show n-5-3 = n-8 by omega]) (by rwa [show n-5-2 = n-7 by omega]))
    omega
  have h₁₀ := sub_u_ne (by decide) (by omega) z₈
  have z₉ : value 2 3 (n-9) = 0 := by
    by_cases hz : value 2 3 (n-9) = 0
    · exact hz
    have := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) h₇
      (by rwa [show n-7-3 = n-8-2 by omega]) (by rwa [show n-7-2 = n-9 by omega]))
    omega
  have hq : value 2 3 (n/3-3) ≠ 0 := by
    apply quotient_ne (d := 3) (Or.inr rfl) (by omega)
    rwa [show 3*(n/3-3) = n-9 by omega]
  apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ (h.third.left23.mpr hq)
  rwa [show 3*(n/3-1) = n-3 by omega]

theorem Aligned.two23 (h : Aligned 2 3 n (k+2)) :
    value 2 3 (n-2) = 0 ↔ ¬ leftBit (n/2) := by
  have ha := h.aligned
  constructor
  · intro hz
    unfold leftBit
    apply quotient_ne (d := 2) (Or.inl rfl) (by omega)
    rwa [show 2*(n/2-1) = n-2 by omega]
  intro hn
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨by rw [show n-2-3 = n-5 by omega]; exact h.five23,
    by rw [show n-2-2 = n-4 by omega]; exact h.four23, ?_⟩
  intro g
  rcases gate_cases g with ⟨_, hz⟩ | ⟨_, _⟩
  · apply hn
    unfold leftBit
    rwa [show n/2-1 = (n-2)/2 by omega]
  · omega

theorem Aligned.separated23 (h : Aligned 2 3 n (k+2)) :
    leftBit n → ¬ leftBit (n/2) :=
  fun hz => h.two23.mp (h.two_of_left hz)

theorem Aligned.third23 (h : Aligned 2 3 n (k+2)) :
    leftBit n ↔ leftBit (n/3) := by
  have ha := h.aligned
  have hb := h.half.aligned
  constructor
  · intro hz
    have h₆ : value 2 3 (n-6) ≠ 0 := by
      intro z₆
      apply h.separated23 hz
      apply h.half.left23.mpr
      apply quotient_ne (d := 2) (Or.inl rfl) (by omega)
      rwa [show 2*(n/2-3) = n-6 by omega]
    have g := gate_of_ne (by decide) (by decide) (by omega) (h.left23.mp hz)
      (by rwa [show n-3-3 = n-6 by omega])
      (by rw [show n-3-2 = n-5 by omega]; exact h.five23)
    rcases gate_cases g with ⟨_, _⟩ | ⟨_, z⟩
    · omega
    · unfold leftBit
      rwa [show n/3-1 = (n-3)/3 by omega]
  intro hz
  apply h.left23.mpr
  intro z₃
  apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ hz
  rwa [show 3*(n/3-1) = n-3 by omega]

theorem Aligned.one23 (h : Aligned 2 3 n (k+2)) :
    value 2 3 (n+1) = 0 ↔ leftBit (n/2) := by
  have ha := h.aligned
  have hg : 0 ∉ divValues 2 3 (n+1) := by
    intro g
    have := gate_dvd g
    omega
  rw [real_zero_iff (by decide) (by decide) (by omega),
    show n+1-3 = n-2 by omega, show n+1-2 = n-1 by omega]
  constructor
  · rintro ⟨h₂, _⟩
    exact Classical.byContradiction fun hn => h₂ (h.two23.mpr hn)
  intro hb
  exact ⟨fun hz => h.two23.mp hz hb, fun hz => h.separated23 hz hb, hg⟩

private theorem no_gate_iff (hm : 0 < m) :
    0 ∉ divValues 2 3 m ↔
      (2 ∣ m → value 2 3 (m/2) ≠ 0) ∧ (3 ∣ m → value 2 3 (m/3) ≠ 0) := by
  constructor
  · intro hn
    constructor
    · intro hd hz
      exact hn (List.mem_map.mpr ⟨m/2,
        mem_divisions.mpr ⟨2, by decide, by decide, hm, hd, rfl⟩, hz⟩)
    · intro hd hz
      exact hn (List.mem_map.mpr ⟨m/3,
        mem_divisions.mpr ⟨3, by decide, by decide, hm, hd, rfl⟩, hz⟩)
  rintro ⟨h₂, h₃⟩ g
  rcases gate_cases g with ⟨hd, hz⟩ | ⟨hd, hz⟩
  · exact h₂ hd hz
  · exact h₃ hd hz

theorem Aligned.plus_two23 (h : Aligned 2 3 n (k+3)) :
    value 2 3 (n+2) = 0 ↔ ¬ leftBit n ∧ ¬ leftBit (n/2/2) := by
  have ha := h.aligned
  rw [real_zero_iff (by decide) (by decide) (by omega),
    show n+2-3 = n-1 by omega, show n+2-2 = n by omega,
    no_gate_iff (by omega), show (n+2)/2 = n/2+1 by omega]
  simp [ne_eq, h.nonzero, show 2 ∣ n+2 by omega, show ¬ 3 ∣ n+2 by omega, h.half.one23,
    leftBit]

/-! ## The explicit zero pattern -/

/-- At most six bits are used, indexed from 0 to 5. Only the displayed
offsets can be exceptions to the residues 2 and 3 modulo 5. -/
def profile (a : Nat → Prop) (m : Nat) : Prop :=
  match m with
  | 1 => a 1
  | 2 => ¬ a 0 ∧ ¬ a 2
  | 3 => ¬ a 1
  | 4 => a 0 ∧ a 3
  | 7 | 12 => ¬ (a 0 ∧ a 3)
  | 8 | 13 | 33 => ¬ (a 1 ∧ a 4)
  | 11 => a 1 ∧ a 4
  | 22 => ¬ (a 2 ∧ a 5)
  | _ => m % 5 = 2 ∨ m % 5 = 3

variable {a b : Nat → Prop}

theorem profile.stable (a : Nat → Prop) (hm : 34 ≤ m) :
    profile a m ↔ m % 5 = 2 ∨ m % 5 = 3 := by
  unfold profile
  split <;> omega

private theorem profile.support (hm : 12 ≤ m) (hz : profile a m) :
    m % 5 = 2 ∨ m % 5 = 3 := by
  unfold profile at hz
  split at hz <;> omega

private theorem profile.congr (h : ∀ i, i ≤ 5 → (a i ↔ b i)) (m : Nat) :
    profile a m ↔ profile b m := by
  unfold profile
  split <;> simp [h 0 (by decide), h 1 (by decide), h 2 (by decide),
    h 3 (by decide), h 4 (by decide), h 5 (by decide)]

private theorem profile.small_step (ha : ∀ i, i < 5 → a i → ¬ a (i+1))
    (hlo : 3 ≤ m) (hhi : m < 37) :
    profile a m ↔ ¬ profile a (m-3) ∧ ¬ profile a (m-2) ∧
      (2 ∣ m → ¬ profile (fun i => a (i+1)) (m/2)) ∧
      (3 ∣ m → ¬ profile a (m/3)) := by
  have h₀ := ha 0 (by decide)
  have h₁ := ha 1 (by decide)
  have h₂ := ha 2 (by decide)
  have h₃ := ha 3 (by decide)
  have h₄ := ha 4 (by decide)
  have hc : m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨
      m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 ∨ m = 18 ∨
      m = 19 ∨ m = 20 ∨ m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 ∨
      m = 27 ∨ m = 28 ∨ m = 29 ∨ m = 30 ∨ m = 31 ∨ m = 32 ∨ m = 33 ∨ m = 34 ∨
      m = 35 ∨ m = 36 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp +decide [profile] <;> grind

/-- Above the transient the child offsets are at least 12. Any remaining
exceptions at those offsets can only remove zeros from the two classes. -/
theorem profile.step (ha : ∀ i, i < 5 → a i → ¬ a (i+1)) (hm : 3 ≤ m) :
    profile a m ↔ ¬ profile a (m-3) ∧ ¬ profile a (m-2) ∧
      (2 ∣ m → ¬ profile (fun i => a (i+1)) (m/2)) ∧
      (3 ∣ m → ¬ profile a (m/3)) := by
  by_cases hs : m < 37
  · exact profile.small_step ha hm hs
  rw [profile.stable a (by omega), profile.stable a (m := m-3) (by omega),
    profile.stable a (m := m-2) (by omega)]
  constructor
  · intro h
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro hd hz
      have := profile.support (by omega) hz
      omega
    · intro hd hz
      have := profile.support (by omega) hz
      omega
  rintro ⟨h₃, h₂, hg⟩
  clear hg ha
  have hc : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hc with h | h | h | h | h <;> omega

/-! ## From the grid to the pattern -/

theorem Aligned.restrict {u v t : Nat} (h : Aligned u v n k) (ht : t ≤ k) :
    Aligned u v n t :=
  ⟨Nat.dvd_trans (Nat.pow_dvd_pow 6 ht) h.dvd, h.clear.restrict ht⟩

theorem Aligned.column {u v : Nat} (h : Aligned u v n k) (hi : i ≤ k) :
    Aligned u v (n/2^i) (k-i) := by
  induction i generalizing k n with
  | zero => simpa
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.pow_succ, Nat.mul_comm (2^i), ← Nat.div_div_eq_div_mul]
      simpa using ih h.half (by omega)

def bits (n i : Nat) : Prop := leftBit (n/2^i)

private theorem bits.half (n : Nat) : bits (n/2) = fun i => bits n (i+1) := by
  funext i
  unfold bits
  rw [Nat.pow_succ, Nat.mul_comm (2^i), Nat.div_div_eq_div_mul]

private theorem Aligned.bits_third (h : Aligned 2 3 n (k+7)) (i : Nat) (hi : i ≤ 5) :
    bits (n/3) i ↔ bits n i := by
  have hp : Aligned 2 3 (n/2^i) (0+2) :=
    (h.column (i := i) (by omega)).restrict (by omega)
  unfold bits
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 3, ← Nat.div_div_eq_div_mul]
  exact hp.third23.symm

private theorem Aligned.bits_separated (h : Aligned 2 3 n (k+7)) (i : Nat) (hi : i < 5) :
    bits n i → ¬ bits n (i+1) := by
  have hp : Aligned 2 3 (n/2^i) (0+2) :=
    (h.column (i := i) (by omega)).restrict (by omega)
  unfold bits
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  exact hp.separated23

private theorem Aligned.seed23 (h : Aligned 2 3 n (k+7)) (hm : m < 3) :
    value 2 3 (n+m) = 0 ↔ profile (bits n) m := by
  have hc : m = 0 ∨ m = 1 ∨ m = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · simp [profile, h.nonzero]
  · simpa [profile, bits] using h.one23
  · simpa [profile, bits, Nat.div_div_eq_div_mul] using h.plus_two23

/-- The entire transient and the subsequent exact pattern are determined
by six bits from the left column of the grid. -/
theorem Aligned.forward23 (h : Aligned 2 3 n (k+7)) (hm : m < 3 * 2^k) :
    value 2 3 (n+m) = 0 ↔ profile (bits n) m := by
  induction k generalizing n m with
  | zero => exact h.seed23 (by simpa using hm)
  | succ k ih =>
    rw [Nat.pow_succ] at hm
    have ha := h.aligned
    induction m using Nat.strongRecOn with
    | ind m inner =>
      by_cases hs : m < 3
      · exact h.seed23 hs
      have h₃ := inner (m-3) (by omega) (by omega)
      have h₂ := inner (m-2) (by omega) (by omega)
      have hd₂ := ih (m := m/2) h.half (by omega)
      have hd₃ := ih (m := m/3) h.third (by omega)
      rw [bits.half] at hd₂
      rw [profile.congr h.bits_third] at hd₃
      rw [real_zero_iff (by decide) (by decide) (by omega), no_gate_iff (by omega),
        show n+m-3 = n+(m-3) by omega, show n+m-2 = n+(m-2) by omega,
        show (n+m)/2 = n/2 + m/2 by omega, show (n+m)/3 = n/3 + m/3 by omega,
        show 2 ∣ n+m ↔ 2 ∣ m by omega, show 3 ∣ n+m ↔ 3 ∣ m by omega]
      simp only [ne_eq, h₃, h₂, hd₂, hd₃]
      exact (profile.step h.bits_separated (by omega)).symm

theorem forward23 (hd : 6^(k+7) ∣ n) (hg : Clear 2 3 n (k+7)) (hm : m < 3 * 2^k)
    (hs : 34 ≤ m) : value 2 3 (n+m) = 0 ↔ m % 5 = 2 ∨ m % 5 = 3 :=
  (Aligned.forward23 ⟨hd, hg⟩ hm).trans (profile.stable _ hs)

theorem Deep.pattern23 (h : Deep 2 3) : ArbitrarilyLong 2 3 := by
  intro L
  have hp : L + 34 < 3 * 2^(L+4) := by
    induction L with
    | zero => decide
    | succ L ih => rw [Nat.pow_succ _ (L+4)]; omega
  obtain ⟨n, _, hd, hg⟩ := h (L+4+7)
  refine ⟨n+34, n, ?_⟩
  intro x hlo hhi hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ x by omega)
  apply (forward23 hd hg (by omega) (by omega)).mpr
  unfold flank at hx
  omega

end IMark.Long.Grid
