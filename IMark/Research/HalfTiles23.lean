import IMark.Research.HalfTiles
import IMark.Research.HalfTiles23Book
import IMark.Research.Tiles23

/-!
# Lower density 3/10 forces upper density at least 47/120

The two intervals have respective origins x and 2x.
-/

namespace IMark.Long.HalfTiles23

theorem sharp_iff : Floor.Sharp 2 3 ↔ HalfTiles.Coupled 2 3 282 :=
  ⟨fun h => HalfTiles.coupled valid Local.impossible (Tiles23.sharp_iff.mp h),
    HalfTiles.Coupled.sharp⟩

end IMark.Long.HalfTiles23
