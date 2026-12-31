import IMark.Research.HalfTiles
import IMark.Research.HalfTiles14Book
import IMark.Research.Tiles14

/-!
# Lower density 3/10 forces upper density at least 23/60

The two intervals have respective origins x and 2x.
-/

namespace IMark.Long.HalfTiles14

theorem sharp_iff : Floor.Sharp 1 4 ↔ HalfTiles.Coupled 1 4 276 :=
  ⟨fun h => HalfTiles.coupled valid Local.impossible (Tiles14.sharp_iff.mp h),
    HalfTiles.Coupled.sharp⟩

end IMark.Long.HalfTiles14
