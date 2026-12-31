import IMark.Research.Transfer14FrontBridge
import IMark.Research.Transfer14FrontBook14

/-!
# Verified finite transition for subtractions 1 and 4

Every sufficiently large extra zero in an enabled state either has
another one thirty sites later or admits the indicated scored step.
-/

namespace IMark.Long.Front14

theorem jump : config.Jump :=
  Front.Local.jump_of_book (by decide) (by decide) (by decide) impossible

end IMark.Long.Front14
