import IMark.Game

/-!
# A local test for convergence

`Gate s D m` says that a division from `m` reaches a true zero. If a gate
is followed (one subtraction step later) by a non-gate, every trace gives
zero at the latter position. Thus a disagreement at the end of a window
forces a nondecreasing sequence of gate indicators throughout the window.
-/

namespace IMark

variable {s n m a c d i j r : Nat} {D : List Nat} {f : Nat → Nat}

def Gate (s : Nat) (D : List Nat) (m : Nat) : Prop :=
  0 ∈ divValues s D m

theorem gate_iff : Gate s D m ↔
    ∃ d ∈ D, 1 < d ∧ 0 < m ∧ d ∣ m ∧ grundy s D (m / d) = 0 := by
  unfold Gate divValues
  rw [List.mem_map]
  constructor
  · rintro ⟨q, hq, hz⟩
    obtain ⟨d, hd, hd', hm, hdiv, rfl⟩ := mem_divisions.mp hq
    exact ⟨d, hd, hd', hm, hdiv, hz⟩
  · rintro ⟨d, hd, hd', hm, hdiv, hz⟩
    exact ⟨_, mem_divisions.mpr ⟨d, hd, hd', hm, hdiv, rfl⟩, hz⟩

theorem gate_mul (hd : d ∈ D) (hd' : 1 < d) (hm : 0 < m)
    (hz : grundy s D m = 0) : Gate s D (d * m) := by
  have hp : 0 < d := by omega
  exact gate_iff.mpr ⟨d, hd, hd', Nat.mul_pos hp hm, Nat.dvd_mul_right _ _,
    by rwa [Nat.mul_div_cancel_left _ hp]⟩

theorem Follows.zero (hf : Follows s D n f) (hm : n + s ≤ m) :
    f m = 0 ↔ f (m - s) ≠ 0 ∧ ¬ Gate s D m := by
  rw [hf m hm, mex_eq_zero_iff]
  simp [Gate, eq_comm]

theorem grundy_zero (hs : 0 < s) (hm : s ≤ m) :
    grundy s D m = 0 ↔ grundy s D (m - s) ≠ 0 ∧ ¬ Gate s D m :=
  (true_follows hs D 0).zero (by omega)

theorem next_nonzero (hs : 0 < s) (hz : grundy s D m = 0) :
    grundy s D (m + s) ≠ 0 := by
  intro h
  exact ((grundy_zero hs (by omega)).mp h).1 (by simpa using hz)

/-- A later mismatch requires an earlier mismatch. -/
theorem Follows.mismatch (hf : Follows s D n f) (hs : 0 < s)
    (hm : n + s ≤ m) (hne : f m ≠ grundy s D m) :
    f (m - s) ≠ grundy s D (m - s) := by
  intro he
  apply hne
  rw [hf m hm, true_follows hs D n m hm, he]

/-- A falling edge forces the same zero in every trace. -/
theorem Follows.reset (hf : Follows s D n f) (hs : 0 < s) (hm : n + s ≤ m)
    (hg : Gate s D m) (hn : ¬ Gate s D (m + s)) : f (m + s) = 0 := by
  apply (hf.zero (by omega)).mpr
  rw [Nat.add_sub_cancel]
  exact ⟨fun hz => ((hf.zero hm).mp hz).2 hg, hn⟩

/-- Along the `c` new positions after `a`, the gates have no falling edge. -/
def Rising (s : Nat) (D : List Nat) (a c : Nat) : Prop :=
  ∀ i j, 0 < i → i ≤ j → j ≤ c →
    Gate s D (a + i * s) → Gate s D (a + j * s)

private theorem mismatch_back (hf : Follows s D n f) (hs : 0 < s)
    (ha : n ≤ a) (hne : f (a + c * s) ≠ grundy s D (a + c * s))
    (hi : i ≤ c) : f (a + i * s) ≠ grundy s D (a + i * s) := by
  induction c with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact hne
  | succ c ih =>
    by_cases he : i = c + 1
    · exact he.symm ▸ hne
    rw [Nat.succ_mul, ← Nat.add_assoc] at hne
    have h := hf.mismatch hs (by omega) hne
    rw [Nat.add_sub_cancel] at h
    exact ih h (by omega)

theorem rising_of_mismatch (hf : Follows s D n f) (hs : 0 < s)
    (ha : n ≤ a) (hne : f (a + c * s) ≠ grundy s D (a + c * s)) :
    Rising s D a c := by
  intro i j hi hij hj hg
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j + 1
    · exact he ▸ hg
    have hg' := ih (by omega) (by omega)
    have ht : n + s ≤ a + j * s := by
      have := Nat.mul_le_mul_right s (show 1 ≤ j by omega)
      omega
    have hbad := mismatch_back hf hs ha hne hj
    rw [Nat.succ_mul, ← Nat.add_assoc] at hbad ⊢
    apply Classical.byContradiction
    intro hn
    exact hbad ((hf.reset hs ht hg' hn).trans ((true_follows hs D n).reset hs ht hg' hn).symm)

/-- Ruling out a rising window of `c` updates proves agreement from
absolute offset `c * s` on, simultaneously for all residue classes. -/
theorem convergence_of_no_rise (hs : 0 < s) (hc : 0 < c)
    (kill : ∀ a, ¬ Rising s D a c) : ConvergesIn s D (c * s) := by
  have hsc := Nat.mul_le_mul_right s (show 1 ≤ c by omega)
  refine ⟨by omega, ?_⟩
  intro n f hf m hm
  let a := m - c * s
  have ha : n ≤ a := by unfold a; omega
  have he : a + c * s = m := by unfold a; omega
  apply Classical.byContradiction
  intro h
  exact kill a (rising_of_mismatch hf hs ha (by rwa [he]))

end IMark
