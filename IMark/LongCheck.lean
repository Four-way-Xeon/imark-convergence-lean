import IMark.BlockSound

/-!
# A proof checker for long disagreements

A candidate bit string is checked with one equation for the true
positions and one equation per guessed trace. The guards cover the
finite prefix, every update, and both endpoints of the disagreement.
-/

namespace IMark.Long

open Bits Blocks

variable {u v a n i b x : Nat}

/-- Read x at a relative offset from a. The initial v bits are
prescribed and all remaining bits obey the update rule. -/
def traceOK (u v n ds b x : Nat) : Bool :=
  (x &&& (2^v-1) == (if b = 0 then 2^v-1 else 0)) &&
  (x >>> v == flipLow n ((x <<< v) ||| (x <<< u) ||| ds) >>> v)

theorem trace_sound {L : Nat} {p : Plane} (hu : 0 < u) (hv : u < v)
    (hw : v ≤ width) (hn : n ≤ width) (hm : a+n ≤ 2 * (width * L))
    (h : prefixOK u v L p = true)
    (ht : traceOK u v n (read (divide p) a) b x = true)
    (hi : i < n) : x.testBit i = true ↔ guess u v a b (a+i) = 0 := by
  simp only [traceOK, Bool.and_eq_true, beq_iff_eq] at ht
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [guess]
    by_cases hseed : i < v
    · rw [ite_eq_right (by omega : ¬ (0 < u ∧ u < v ∧ a+v ≤ a+i))]
      have hh := congrArg (fun y : Nat => y.testBit i) ht.1
      by_cases hb : b = 0 <;> simp [hb, hseed] at hh ⊢ <;> simp [hh]
    · rw [ite_eq_left (by omega : 0 < u ∧ u < v ∧ a+v ≤ a+i)]
      have hh := congrArg (fun y : Nat => y.testBit (i-v)) ht.2
      simp only [Nat.testBit_shiftRight, show v + (i-v) = i by omega] at hh
      rw [hh, flipLow_spec hi, Nat.testBit_or, Bool.or_eq_true,
        Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
        Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        read_divisions hu hv hw h (show i < width by omega) (by omega : a+i < 2 * (width * L)),
        ih (i-v) (by omega) (by omega), ih (i-u) (by omega) (by omega),
        mex_eq_zero_iff]
      simp only [show v ≤ i by omega, show u ≤ i by omega, true_and, List.mem_cons,
        show a+i-v = a+(i-v) by omega, show a+i-u = a+(i-u) by omega]
      simp [or_assoc, eq_comm]

/-- The two last bits have opposite truth values. -/
def check (u v a n L : Nat) (p : Plane) (x y : Nat) : Bool :=
  let ds := read (divide p) a
  prefixOK u v L p && traceOK u v n ds 0 x && traceOK u v n ds 1 y &&
    x.testBit (n-1) && !(y.testBit (n-1))

theorem lower {L y : Nat} {p : Plane} (hu : 0 < u) (hv : u < v) (ha : v ≤ a)
    (hpos : 0 < n) (hw : v ≤ width) (hn : n ≤ width) (hm : a+n ≤ 2 * (width * L))
    (ht : check u v a n L p x y = true) :
    ∀ c, PaperBound u v c → n ≤ c := by
  intro c hc
  simp only [check, Bool.and_eq_true, Bool.not_eq_true'] at ht
  obtain ⟨⟨⟨⟨he, hx⟩, hy⟩, h0⟩, h1⟩ := ht
  have g0 := (trace_sound hu hv hw hn hm he hx (by omega : n-1 < n)).mp h0
  have g1 : guess u v a 1 (a + (n-1)) ≠ 0 := by
    intro hg
    have := (trace_sound hu hv hw hn hm he hy (by omega : n-1 < n)).mpr hg
    simp [h1] at this
  have := difference hu hv ha g0 g1 hc
  omega

end IMark.Long
