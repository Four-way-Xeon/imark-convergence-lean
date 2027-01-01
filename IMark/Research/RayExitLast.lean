import IMark.Research.RayExitAdvance
import IMark.Research.RayExitModel

/-!
# Two exact endpoints, and the entire final band

In the last band, missing ideal losses are precisely the triples of
noncentral intrinsic exceptions. In particular the last extra loss
and last missing loss occur at P and 3P respectively.
-/

namespace IMark.Long.Rank.Phase14.Exit

variable {P x A : Nat}

def Missing (x : Nat) := Ideal x ∧ ¬Z x

def Extra (x : Nat) := Z x ∧ ¬Ideal x

private theorem late_ideal (h : Last P) (lo : 2*P+12 < x)
    (d : 3 ∣ x) (off : ¬5 ∣ x) (b : Bad (x/3)) : Ideal x := by
  have large := h.large
  have shape := h.shape
  rcases b.2 with r|r|r
  · omega
  · refine .inl ⟨by omega,?_⟩
    rintro ⟨e,c⟩
    have := h.clear.centre_dvd (by omega : P < (x+4)/2-10) c
    omega
  refine .inr (.inr ⟨by omega,?_,?_⟩)
  · intro c
    have := h.clear.centre_dvd (by omega : P < x+1-10) c
    omega
  exact fun c => centre_odd c (by omega)

/-- Exact description on the whole interval above 2P+12. -/
theorem Last.projection (h : Last P) (lo : 2*P+12 < x) :
    Missing x ↔ 3 ∣ x ∧ ¬5 ∣ x ∧ Bad (x/3) := by
  constructor
  · rintro ⟨id,nz⟩
    rcases (h.clear.missing (by omega) id).mp nz with ⟨d,b⟩|⟨d,b⟩
    · exact False.elim (h.clear _ (by omega) b)
    refine ⟨d,?_,b⟩
    rcases id with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩ <;> omega
  rintro ⟨d,off,b⟩
  have id := late_ideal h lo d off b
  exact ⟨id,(h.clear.missing (by omega) id).mpr (.inr ⟨d,b⟩)⟩

theorem Last.endpoints (h : Last P) : Extra P ∧ Missing (3*P) := by
  have large := h.large
  have shape := h.shape
  refine ⟨⟨h.hit.1,bad_excludes h.hit⟩,(h.projection (by omega : 2*P+12 < 3*P)).mpr
    ⟨by omega,by omega,?_⟩⟩
  simpa only [Nat.mul_div_cancel_left _ (by decide : 0 < 3)] using h.hit

theorem Last.included_iff (h : Last P) :
    (∀ x, A < x → Z x → Ideal x) ↔ P ≤ A := by
  have large := h.large
  constructor
  · intro all
    exact Nat.le_of_not_gt fun lt => h.endpoints.1.2 (all P lt h.endpoints.1.1)
  exact fun le _ lo => h.clear.included (by omega) (by omega)

theorem Last.reverse_iff (h : Last P) :
    (∀ x, A < x → Ideal x → Z x) ↔ 3*P ≤ A := by
  have large := h.large
  constructor
  · intro all
    exact Nat.le_of_not_gt fun lt => h.endpoints.2.2 (all _ lt h.endpoints.2.1)
  exact fun le _ lo => (h.clear.exact (by omega) (by omega)).mpr

theorem Last.exact_iff (h : Last P) :
    (∀ x, A < x → (Z x ↔ Ideal x)) ↔ 3*P ≤ A := by
  constructor
  · exact fun all => h.reverse_iff.mp (fun x lo => (all x lo).mpr)
  intro le
  exact fun x lo => ⟨(h.included_iff.mpr (by omega : P ≤ A)) x lo,
    (h.reverse_iff.mpr le) x lo⟩

end IMark.Long.Rank.Phase14.Exit
