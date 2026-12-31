import IMark.Reset

/-!
# Bounds from short runs of division-to-zero moves

A bound `r` on gate runs gives a bound `r+1` on runs of nonzero
Grundy values. Multiplication by a legal divisor sends zeros to gates.
This produces a gate early enough to force a falling edge.
-/

namespace IMark

variable {s a c r m i d : Nat} {D : List Nat}

/-- Every `r+1` consecutive members of a subtraction progression contain
a position with no division to a zero. -/
def RunBound (s : Nat) (D : List Nat) (r : Nat) : Prop :=
  ∀ x, ∃ i ≤ r, ¬ Gate s D (x + i * s)

/-- Every `r+2` consecutive members contain a true zero. -/
theorem RunBound.zero_near (h : RunBound s D r) (hs : 0 < s) (x : Nat) :
    ∃ i ≤ r + 1, grundy s D (x + i * s) = 0 := by
  obtain ⟨i, hi, hn⟩ := h (x + s)
  rw [Nat.add_right_comm] at hn
  by_cases hz : grundy s D (x + i * s) = 0
  · exact ⟨i, by omega, hz⟩
  refine ⟨i + 1, by omega, ?_⟩
  rw [Nat.succ_mul, ← Nat.add_assoc]
  exact (grundy_zero hs (by omega)).mpr ⟨by simpa using hz, hn⟩

/-- The initial part of any rising window has to be gate-free. -/
theorem Rising.off (h : Rising s D a c) (hr : RunBound s D r)
    (hi : 0 < i) (hroom : i + r ≤ c) : ¬ Gate s D (a + i * s) := by
  intro hg
  obtain ⟨j, hj, hn⟩ := hr (a + i * s)
  apply hn
  rw [Nat.add_assoc, ← Nat.add_mul]
  exact h i (i + j) hi (by omega) (by omega) hg

/-- `d` can be reached by moving forward at most `d` steps of size `s`.
The number-theoretic criterion is proved separately. -/
def Reachable (s d : Nat) : Prop :=
  ∀ a, ∃ j, 0 < j ∧ j ≤ d ∧ d ∣ a + j * s

/-- A short index calculation used both for the uniform bound and for
studying the extremal case one step short of it. -/
theorem Rising.too_short (h : Rising s D a c) (hr : RunBound s D r)
    (hs : 0 < s) (hd : d ∈ D) (hd' : 1 < d)
    (hi : 0 < i) (hdiv : d ∣ a + i * s) :
    c < i + d * (r + 1) + r := by
  obtain ⟨x, hx⟩ := hdiv
  have hxpos : 0 < x := by
    have := Nat.mul_pos hi hs
    apply Classical.byContradiction
    intro h0
    rw [show x = 0 by omega, Nat.mul_zero] at hx
    omega
  obtain ⟨j, hj, hz⟩ := hr.zero_near hs x
  have hg := gate_mul hd hd' (show 0 < x + j * s by omega) hz
  rw [Nat.mul_add, ← hx, ← Nat.mul_assoc, Nat.add_assoc, ← Nat.add_mul] at hg
  have := Nat.mul_le_mul_left d hj
  apply Classical.byContradiction
  intro hlen
  exact h.off hr (by omega) (by omega) hg

/-- Main transfer principle. The step count is in heap positions, not
in the number of updates of a single residue class. -/
theorem convergence_of_runBound (hs : 0 < s) (hd : d ∈ D) (hd' : 1 < d)
    (hreach : Reachable s d) (hr : RunBound s D r) :
    ConvergesIn s D ((d * (r + 2) + r) * s) := by
  have hcalc : d * (r + 2) = d * (r + 1) + d := Nat.mul_succ d (r + 1)
  apply convergence_of_no_rise hs (by omega)
  intro a h
  obtain ⟨i, hi, hid, hdiv⟩ := hreach a
  have := h.too_short hr hs hd hd' hi hdiv
  omega

end IMark
