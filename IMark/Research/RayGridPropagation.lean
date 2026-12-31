import IMark.Research.RayGridLocal

/-!
# Extending the phases on a quotient grid

Passing down two levels brings the selected phase back to residue 2
or 3. The four quotient paths include the same mixed quotient twice.
The two orientations agree there. On returning up the grid, the two
subtraction options determine every position and neither division
can block a prescribed zero.
-/

namespace IMark.Long.RayGrid

open Tracks

variable {m n s t i j k L : Nat}

/-- Agreement with one phase, at offsets −2 through L. -/
def Path (m s L : Nat) : Prop :=
  ∀ i, i ≤ L+2 → (value 2 3 (5*m+i-2) = 0 ↔ fits s i)

private theorem fits_eq (he : s%5 = t%5) (i : Nat) : fits s i ↔ fits t i := by
  unfold fits
  omega

private theorem Path.relabel (h : Path m s L) (he : s%5 = t%5) : Path m t L :=
  fun i hi => (h i hi).trans (fits_eq he i)

private theorem Frame.relabel (h : Frame m s) (he : s%5 = t%5) : Frame m t :=
  fun i hi => (h i hi).trans (fits_eq he i)

private theorem Frame.zero (h : Frame m s) (hs : s = 2 ∨ s = 3) : value 2 3 (5*m) = 0 := by
  have he := (h 2 (by decide)).mpr (by unfold fits; omega)
  rwa [Nat.add_sub_cancel] at he

private theorem Frame.unique (h : Frame m s) (g : Frame m t)
    (hs : s = 2 ∨ s = 3) (ht : t = 2 ∨ t = 3) : s = t := by
  have := (h 1 (by decide)).symm.trans (g 1 (by decide))
  unfold fits at this
  omega

private theorem recurrence (s : Nat) (hi : 3 ≤ i) :
    fits s i ↔ ¬ fits s (i-3) ∧ ¬ fits s (i-2) := by
  unfold fits
  omega

private theorem avoid_half (hs : fits s i) (he : 2 ∣ i) : ¬ fits (3*s) (i/2+1) := by
  unfold fits at *
  have h : s%5 = 0 ∨ s%5 = 1 ∨ s%5 = 2 ∨ s%5 = 3 ∨ s%5 = 4 := by omega
  rcases h with h|h|h|h|h <;> omega

private theorem avoid_third (hs : fits s i) (he : i%3 = 2) : ¬ fits (2*s) (i/3+2) := by
  unfold fits at *
  have h : s%5 = 0 ∨ s%5 = 1 ∨ s%5 = 2 ∨ s%5 = 3 ∨ s%5 = 4 := by omega
  rcases h with h|h|h|h|h <;> omega

/-- A compatible phase in both quotient paths doubles the known length. -/
theorem extend (hm : 0 < m) (hd : 6 ∣ m) (hf : Frame m s)
    (h₂ : Path (m/2) (3*s) L) (h₃ : Path (m/3) (2*s) L) : Path m s (2*L+1) := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < 3
    · exact hf _ h
    have lo : 3 ≤ 5*m+i-2 := by omega
    rw [real_zero_iff (by decide) (by decide) lo,
      show 5*m+i-2-3 = 5*m+(i-3)-2 by omega,
      show 5*m+i-2-2 = 5*m+(i-2)-2 by omega]
    have e₂ := ih (i-2) (by omega) (by omega)
    have e₃ := ih (i-3) (by omega) (by omega)
    constructor
    · rintro ⟨hv,hu,_⟩
      exact (recurrence s (by omega)).mpr ⟨mt e₃.mpr hv,mt e₂.mpr hu⟩
    · intro hs
      obtain ⟨hv,hu⟩ := (recurrence s (by omega)).mp hs
      refine ⟨mt e₃.mp hv,mt e₂.mp hu,?_⟩
      intro gate
      rcases gate_cases gate with ⟨he,hz⟩|⟨he,hz⟩
      · apply avoid_half hs (by omega)
        apply (h₂ _ (by omega)).mp
        rwa [show 5*(m/2)+(i/2+1)-2 = (5*m+i-2)/2 by omega]
      · apply avoid_third hs (by omega)
        apply (h₃ _ (by omega)).mp
        rwa [show 5*(m/3)+(i/3+2)-2 = (5*m+i-2)/3 by omega]

private theorem Box.half (h : Box m (k+1)) : Box (m/2) k := by
  intro i j hij
  simpa only [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm (2^i) 2,Nat.mul_assoc]
    using h (i+1) j (by omega)

private theorem Box.third (h : Box m (k+1)) : Box (m/3) k := by
  intro i j hij
  simpa only [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 3 (2^i),
    Nat.mul_comm (3^j) 3,Nat.mul_assoc] using h i (j+1) (by omega)

/-- The extra seven powers of six supply divisibility for the five
layers in the local test and the modulus nine at their centres. -/
structure Ready (m k : Nat) : Prop where
  pos : 0 < m
  dvd : 6^(k+7) ∣ m
  tests : Box m (k+5)

theorem Ready.six (h : Ready m k) : 6 ∣ m :=
  Nat.dvd_trans (Nat.pow_dvd_pow 6 (by omega : 1 ≤ k+7)) h.dvd

theorem Ready.half (h : Ready m (k+1)) : Ready (m/2) k := by
  have := h.pos
  have := h.six
  exact ⟨by omega, (Grid.divisibility (k := k+7) h.dvd).2.1, Box.half h.tests⟩

theorem Ready.third (h : Ready m (k+1)) : Ready (m/3) k := by
  have := h.pos
  have := h.six
  exact ⟨by omega, (Grid.divisibility (k := k+7) h.dvd).2.2, Box.third h.tests⟩

theorem Ready.choose (h : Ready m k) (hz : value 2 3 (5*m) = 0) :
    ∃ s, (s=2 ∨ s=3) ∧ Chosen m s :=
  RayGrid.choose h.pos (Nat.dvd_trans (Nat.pow_dvd_pow 6 (by omega)) h.dvd)
    (fun i j hi => h.tests i j (by omega)) hz

/-- The finite two-level implication iterates without losing precision:
two layers extend the known positive length from L to 4L+3. -/
theorem propagate (h : Ready m (2*k)) (hs : s = 2 ∨ s = 3) (hf : Frame m s) :
    Path m s (4^k-1) := by
  induction k generalizing m s with
  | zero =>
    intro i hi
    exact hf i (by omega)
  | succ k ih =>
    rw [Nat.mul_succ 2 k] at h
    obtain ⟨r,hr,he⟩ := h.choose (hf.zero hs)
    obtain rfl := hf.unique he.1 hs hr
    obtain ⟨_,f₂,f₃,f₄,f₆,f₉⟩ := he
    have switched : 5-s = 2 ∨ 5-s = 3 := by omega
    have p₄ := ih h.half.half switched (by
      rw [Nat.div_div_eq_div_mul]
      exact f₄.relabel (by omega))
    have p₆ := ih h.half.third hs (by
      rw [Nat.div_div_eq_div_mul]
      exact f₆.relabel (by omega))
    have p₉ := ih h.third.third switched (by
      rw [Nat.div_div_eq_div_mul]
      exact f₉.relabel (by omega))
    have p₂ := extend h.half.pos h.half.six f₂
      (p₄.relabel (by omega)) (p₆.relabel (by omega))
    have p₃ := extend h.third.pos h.third.six f₃ (L := 4^k-1)
      (by rw [show m/3/2 = m/2/3 by omega]; exact p₆.relabel (by omega))
      (p₉.relabel (by omega))
    have hp : 0 < 4^k := Nat.pow_pos (by decide)
    rw [show 4^(k+1)-1 = 2*(2*(4^k-1)+1)+1 by rw [Nat.pow_succ];omega]
    exact extend h.pos h.six hf p₂ p₃

theorem pattern (h : Ready m (2*k)) (hz : value 2 3 (5*m) = 0) :
    ∃ s, (s = 2 ∨ s = 3) ∧ Pattern 2 3 (5*m) (5*m+(4^k-1)) s := by
  obtain ⟨s,hs,hf⟩ := h.choose hz
  have hg := propagate h hs hf.1
  refine ⟨s,hs,?_⟩
  intro x hl hr hx
  have he := (hg (x-5*m+2) (by omega)).mpr (by unfold fits;unfold flank at hx;omega)
  rwa [show 5*m+(x-5*m+2)-2 = x by omega] at he

end IMark.Long.RayGrid
