import IMark.Research.TernaryPlay
import IMark.Research.FirstWindow14

/-!
# An interval of ternary limit points for zeros at multiples of five

For the (1,4) game the existence of arbitrarily large losing multiples
of five already forces a nonempty open interval in the closure of their
ternary significands. All quantifiers use integer inequalities. This is
a pointwise criterion. It does not assert that such multiples exist
arbitrarily far out.
-/

namespace IMark.Long.Mantissa

open Rank Waves14 FirstEvent14 IMark.Ternary

variable {a b t m : Nat}

private theorem game14 : Star 1 4 := Or.inl ⟨rfl,rfl⟩

private theorem halfZone {n : Nat} (h : ClearHalf 1 4 36003 n) :
    Zone (5*(n/2)) 36003 := by
  have hx := h.1
  refine ⟨by omega,?_⟩
  intro z hl hr hz
  have hd : 5 ∣ z := by omega
  obtain ⟨k,rfl⟩ := hd
  exact h.2 k (by omega) (by omega)

/-- A left exception has an exact third-scale predecessor until the
bottom of the band. The local radius does not depend on the depth. -/
theorem Band.divisible14 (h : Band 1 4 36003 a b) (hl : a*3^t ≤ m)
    (hr : m ≤ b*3^t) (he : 2 ∣ m) (hz : value 1 4 (5*(m/2)-2) = 0) :
    3^t ∣ m := by
  induction t generalizing m with
  | zero => simp
  | succ t ih =>
    obtain ⟨hd,hy⟩ := from_event ((halfZone (h (t+1) _ hl hr)).trim (by decide)) hz
    rw [Nat.pow_succ, ← Nat.mul_assoc] at hl hr
    have h₃ : 3 ∣ m := by omega
    have ind := ih (m := m/3) (by omega) (by omega) (by omega)
      (by rwa [show m/3/2 = m/2/3 by omega])
    obtain ⟨k,hk⟩ := ind
    refine ⟨k,?_⟩
    rw [Nat.pow_succ, Nat.mul_right_comm, ← hk]
    omega

theorem Band.strip14 (h : Band 1 4 36003 a b) : Strip (center 1 4) a b := by
  refine ⟨?_,fun t m hl hr => Band.stop game14 (by decide) h hl hr,no_triple 1 4⟩
  intro t m hl hr prev p
  have c := h t m hl hr
  have far := c.1
  obtain ⟨he,hy⟩ := first (k := m) (by omega) (of_zone (halfZone c)) prev p
  exact h.divisible14 hl hr (by omega) hy

/-- Under the empty-interior hypothesis, simultaneous gaps at the
seventeen dyadic dilations of the centres propagate to all strict
subintervals of the undilated interval. -/
theorem transfer14 (nd : ND (center 1 4)) : Transfer (center 1 4) 17 :=
  transfer_of_band (r := 36003) game14 (by decide)
    (fun _ _ ha _ band _ _ => band.strip14.gap nd ha)

/-- A qualitative strengthening of the test on multiples of five. -/
theorem pointwise_iff_interior14 : Pointwise 1 4 ↔ Interior (center 1 4) :=
  ⟨fun h => center_interior transfer14 ((pointwise_iff_infinite game14).mp h),
   pointwise_of_interior game14⟩

theorem finite_iff_nd14 :
    (∃ N, ∀ n, N ≤ n → value 1 4 (5*n) ≠ 0) ↔ ND (center 1 4) := by
  constructor
  · rintro ⟨N,hn⟩
    apply Classical.byContradiction
    intro notND
    obtain ⟨m,hm,h⟩ := infinite_of_interior (interior_iff.mpr notND) N
    exact hn m hm h
  · exact fun nd => finite_of_nd nd (transfer14 nd)

end IMark.Long.Mantissa
