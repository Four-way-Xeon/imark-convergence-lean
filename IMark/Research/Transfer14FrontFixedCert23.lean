import IMark.Research.Transfer14FrontFixedBridge
import IMark.Research.Transfer14FrontFixedBook23

/-!
# Verified transition with prescribed clocks for subtractions 2 and 3

Two neighbouring extra zeros and the prescribed block residue force
an advancing step in every enabled state.
-/

namespace IMark.Long.Front23

theorem fixed : config.Fixed :=
  Front.Local.fixed_of_book (by decide) (by decide) (by decide) fixed_impossible

end IMark.Long.Front23
