import IMark.Research.OutcomeTransport
import IMark.Research.TernaryCommon
import IMark.Research.TernaryCover
import IMark.Research.PebbleScale

/-!
# A common-scale criterion for the two starred games

Even after a finite colouring of the extra zeros, one fixed colour
has simultaneous hits in all cells at arbitrarily fine resolutions.
The cell interval, colour, and gap bound within the long stretches
are independent of the resolution. No power of two is applied to the
chosen positions.
-/

namespace IMark.Long.OutcomeLoss

open Rank PebbleScale

variable {u v K : Nat}

private theorem pointwise_of_part (g : Star u v) {P : Nat → Prop}
    (h : CommonScales P) (incl : ∀ x, P x → extra u v x) : Pointwise u v := by
  apply Classical.byContradiction
  intro no
  have cover := forwardCover_of_often (P := extra u v) (U := 7)
    ⟨start,error,3457,transport g⟩ ((often_iff_failure g).mpr no)
  exact (IMark.Ternary.interior_iff.mp h.interior)
    (cover.nd (by decide : 0 < 1) (by simpa using incl))

/-- The same interval and gap bound work for all resolutions. -/
theorem common_iff_pointwise (g : Star u v) :
    CommonScales (extra u v) ↔ Pointwise u v :=
  ⟨fun h => pointwise_of_part g h (fun _ e => e),
   fun h => (dense_of_pointwise g h).common (by decide)⟩

/-- The colour can be fixed before the resolution and stretch length. -/
theorem coloured_iff_pointwise (g : Star u v) (colour : Nat → Nat)
    (hc : ∀ x, extra u v x → colour x < K) :
    (∃ z, z < K ∧ CommonScales (fun y => extra u v y ∧ colour y = z)) ↔
      Pointwise u v := by
  constructor
  · rintro ⟨z,_,h⟩
    exact pointwise_of_part g h (fun _ e => e.1)
  · intro h
    apply (dense_of_pointwise g h).common_of_cover (by decide)
      (fun z y => extra u v y ∧ colour y = z)
    exact fun y hy => ⟨colour y,hc y hy,hy,rfl⟩

/-- In particular all selected extra zeros can be required to have
one and the same residue for any prescribed positive modulus. -/
theorem congruent_iff_pointwise (g : Star u v) (hk : 0 < K) :
    (∃ z, z < K ∧ CommonScales (fun y => extra u v y ∧ y%K = z)) ↔
      Pointwise u v :=
  coloured_iff_pointwise g (fun y => y%K) (fun y _ => Nat.mod_lt y hk)

end IMark.Long.OutcomeLoss
