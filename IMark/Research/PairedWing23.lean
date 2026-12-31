import IMark.Research.Waves23

/-!
# A regular right interval on matching ternary levels

A fixed radius suffices on every level. An exceptional left zero at an
even centre would descend through exact thirds, staying within the band,
until it reached an impossible residue on level zero. We keep the factors
2, 3, 4 and 6 in this argument to cover the possible division inputs.
-/

namespace IMark.Long.PairedSpread23

open Tracks Waves23 OffsetGrid

variable {b d x y j : Nat}

/-- The prescribed lower row at a multiple b of 243. -/
structure Background (b : Nat) : Prop where
  aligned : 3^5 ∣ b
  zones : ∀ j n, b*3^j ≤ n → n ≤ (b+100)*3^j → 5 ∣ n → Zone n (13000*3^5)

/-- The ordinary pair of zeros in a block. -/
def Pair (x : Nat) := value 2 3 (x+2) = 0 ∧ value 2 3 (x+3) = 0

theorem Pair.center (h : Pair x) : value 2 3 x ≠ 0 :=
  fun z => add_u_ne (by decide) z h.1

theorem Pair.left (h : Pair x) (hx : 1 ≤ x) : value 2 3 (x-1) ≠ 0 := by
  intro z
  apply add_v_ne (by decide : 0 < 3) z
  rw [show x-1+3 = x+2 by omega]
  exact h.1

theorem Pair.right (h : Pair x) : value 2 3 (x+1) ≠ 0 :=
  fun z => add_u_ne (by decide) z h.2

private abbrev Divisor (d : Nat) := d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6

private theorem project (hd : Divisor d) (h : Zone (d*x) (13000*3^5)) :
    Zone x (2100*3^5) := by
  rcases hd with rfl|rfl|rfl|rfl|rfl
  · rw [Nat.one_mul] at h
    exact h.trim (by decide)
  · exact h.half rfl (by decide)
  · exact h.third rfl (by decide)
  · have h₂ : Zone (2*x) (4200*3^5) := h.half (by omega) (by decide)
    exact h₂.half rfl (by decide)
  · have h₃ : Zone (3*x) (6300*3^5) := h.half (by omega) (by decide)
    exact h₃.third rfl (by decide)

private theorem Background.even (h : Background b) (hd : Divisor d)
    (hl : b*3^j < d*x) (hu : d*x ≤ (b+100)*3^j) (hm : 5 ∣ x) (he : 2 ∣ x) :
    ¬ L x := by
  intro hx
  induction j generalizing x with
  | zero =>
    rw [Nat.pow_zero,Nat.mul_one] at hl hu
    have hz := project hd (h.zones 0 (d*x) (by simpa using Nat.le_of_lt hl) (by simpa using hu) (Nat.dvd_mul_left_of_dvd hm d))
    have h₃ := (even_source (hz.trim (by decide)) hx he).1
    have hpow : 3^5 ∣ x := by
      rcases left_residues (k := 5) hz hx with a | a
      · exact a
      · have := hz.left
        omega
    have := Nat.dvd_mul_left_of_dvd hpow d
    have := h.aligned
    omega
  | succ j ih =>
    have hz := project hd (h.zones _ _ (Nat.le_of_lt hl) hu (Nat.dvd_mul_left_of_dvd hm d))
    obtain ⟨h₃,hx'⟩ := even_source (hz.trim (by decide)) hx he
    have eq : d*x = d*(x/3)*3 := by rw [Nat.mul_assoc,Nat.div_mul_cancel h₃]
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hl hu
    exact ih (x := x/3) (by omega) (by omega) (by omega) (by omega) hx'

private theorem Background.left (h : Background b) (hd : Divisor d)
    (hl : b*3^j+30 < d*x) (hu : d*x ≤ (b+100)*3^j) (hm : 5 ∣ x) : ¬ L x := by
  intro hx
  by_cases he : 2 ∣ x
  · exact h.even hd (by omega) hu hm he hx
  have hz := project hd (h.zones _ _ (by omega) hu (Nat.dvd_mul_left_of_dvd hm d))
  have not3 := odd_excluded (hz.trim (by decide)) hx he
  obtain ⟨hx',_⟩ := (originL (hz.trim (by decide)) hx).resolve_left (fun a => not3 a.1)
  have hs : d*(x-5) = d*x - d*5 := Nat.mul_sub _ _ _
  have hb : d ≤ 6 := by unfold Divisor at hd; omega
  exact h.even (j := j) hd (by omega) (by omega) (by omega) (by omega) hx'

private theorem Background.right (h : Background b) (hd : d = 1 ∨ d = 2 ∨ d = 3)
    (hl : b*3^j+30 < d*x) (hu : d*x ≤ (b+100)*3^j) (hm : 5 ∣ x) : ¬ R x := by
  intro hx
  have hz := project (by unfold Divisor; omega : Divisor d)
    (h.zones _ _ (by omega) hu (Nat.dvd_mul_left_of_dvd hm d))
  obtain ⟨he,hx'⟩ := originR (hz.trim (by decide)) hx
  have eq : d*2*(x/2) = d*x := by rw [Nat.mul_assoc,Nat.mul_div_cancel' he]
  exact h.left (j := j) (d := d*2) (by unfold Divisor; omega) (by omega) (by omega) (by omega) hx'

/-- Beyond the fixed margin the whole interval is in the ordinary phase. -/
theorem Background.regular (h : Background b)
    (hl : b*3^j+30 < x) (hu : x+5 ≤ (b+100)*3^j) (hm : 5 ∣ x) : Pair x := by
  have hz := h.zones j x (by omega) (by omega) hm
  have hn : value 2 3 x ≠ 0 := weight_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 13000*3^5)
    (hz.high x (by omega) (by omega) rfl))
  have hl' := h.left (d := 1) (x := x) (j := j) (by decide) (by omega) (by omega) hm
  have hr' := h.right (d := 1) (x := x) (j := j) (by decide) (by omega) (by omega) hm
  constructor
  · apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ x+2)).mpr
    refine ⟨by rw [show x+2-3 = x-1 by omega]; exact hl', by simpa using hn, ?_⟩
    intro g
    rcases gate_cases g with ⟨hd, he⟩ | ⟨hd, he⟩
    · apply h.right (d := 2) (x := x/2) (j := j) (by decide) (by omega) (by omega) (by omega)
      unfold R
      rwa [show x/2+1 = (x+2)/2 by omega]
    · apply h.left (d := 3) (x := (x+5)/3) (j := j) (by decide) (by omega) (by omega) (by omega)
      change value 2 3 ((x+5)/3-1) = 0
      rwa [show (x+5)/3-1 = (x+2)/3 by omega]
  · apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) (by omega : 3 ≤ x+3)).mpr
    refine ⟨by simpa using hn, hr', ?_⟩
    intro g
    rcases gate_cases g with ⟨hd, he⟩ | ⟨hd, he⟩
    · apply h.left (d := 2) (x := (x+5)/2) (j := j) (by decide) (by omega) (by omega) (by omega)
      change value 2 3 ((x+5)/2-1) = 0
      rwa [show (x+5)/2-1 = (x+3)/2 by omega]
    · apply h.right (d := 3) (x := x/3) (j := j) (by decide) (by omega) (by omega) (by omega)
      unfold R
      rwa [show x/3+1 = (x+3)/3 by omega]

end IMark.Long.PairedSpread23
