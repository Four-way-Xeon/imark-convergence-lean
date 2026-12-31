import IMark.Research.Transfer23Book
import IMark.Research.Transfer23Sound
import IMark.Research.Transfer23Bridge
import IMark.Research.TransferReverse
import IMark.Research.TwoLayers

/-!
# Reducing the second starred game to its zero layer

The numerical resolution certificate, the Boolean diagram and the
embedding in the true game are separate modules. Closing the diagram
leaves an additive delay of 612 for the second binary layer.
-/

namespace IMark.Long.Rank

open Transfer.Local23 Transfer.Local23.Bridge

variable {c : Nat}

theorem diagram23_impossible (x : Model) (h : x.Laws) : False :=
  impossible h.satisfies

theorem transfer23 (h : Sync 2 3 c (block 2 3 0)) :
    Sync 2 3 (c+612) (block 2 3 1) :=
  transfer diagram23_impossible (Nat.le_trans (by decide) (zero_sync_lower star23 h)) h

theorem bound_of_zero23 (h : Sync 2 3 c (block 2 3 0)) :
    PaperBound 2 3 (2*c+685) := by
  have he : 2*c+685 = c+(c+612)+High.delay 2 := by
    change 2*c+685 = c+(c+612)+73
    omega
  rw [he]
  exact bound_of_low star23 (by omega) h (transfer23 h)

theorem bound_iff_zero23 :
    (∃ c, PaperBound 2 3 c) ↔ ∃ c, Sync 2 3 c (block 2 3 0) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_, zero_of_bound star23 h⟩
  · rintro ⟨c,h⟩
    exact ⟨_, bound_of_zero23 h⟩

theorem bound_iff_gaps23 :
    (∃ c, PaperBound 2 3 c) ↔ ∃ r, BoundedGaps 2 3 (block 2 3 0) 28 r := by
  rw [bound_iff_zero23]
  constructor
  · rintro ⟨c,h⟩
    have hc := zero_sync_lower star23 h
    exact ⟨c-28, gaps23.mp (by rwa [show 28+(c-28) = c by omega])⟩
  · rintro ⟨r,h⟩
    exact ⟨28+r, gaps23.mpr h⟩

end IMark.Long.Rank
