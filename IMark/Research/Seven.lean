import IMark.Research.SevenBands
import IMark.Research.PeriodicSync

/-!
# Uniform convergence for every subtraction pair of sum seven

At each Boolean level, compare two arbitrary traces. A four-state
calculation certifies either a common fixed bit, agreement without
knowing the bit, or no information. Starting at any large multiple of
42, the final six positions of a length-49 calculation always agree.
-/

namespace IMark.Long.Seven

open Rank

variable {u v j : Nat}

private theorem certified : ∀ u : Fin 4, 0 < u.val → ∀ j : Fin 4,
    Periodic.ready u.val (7-u.val) 42 43 (letters u.val j.val) = true := by
  decide +kernel

theorem sync (hu : 0 < u) (hv : u < 7-u) (hj : j < 4) :
    Sync u (7-u) 85 (block u (7-u) j) :=
  Periodic.sync_of_ready hu hv (P := 42) (t := 42) (d := 43)
    (L := letters u j) (by decide) (by decide) (by decide)
    (fun _ hm => letter_mem hu hv (by omega)) (certified ⟨u, by omega⟩ hu ⟨j, hj⟩)

/-- All three games admit a uniform bound for the full Grundy values.
The constant is a sufficient bound and is not claimed to be optimal. -/
theorem bound (hu : 0 < u) (hv : u < v) (hs : u+v = 7) :
    PaperBound u v 340 := by
  have he : v = 7-u := by omega
  subst v
  exact of_layers hu hv (c := 85) (by omega) (fun _ hj => sync hu hv hj)

end IMark.Long.Seven
