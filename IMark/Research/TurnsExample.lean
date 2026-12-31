import IMark.Research.TurnsPair
import IMark.Research.SparseBounds

/-!
# A longest path to a specified endpoint

Reuse the checked jump certificate without generating another table.
The equality concerns this one endpoint, not a maximum over all heaps.
-/

namespace IMark.Long.Rank.Turns

theorem million_path : Path 2 3 gate23 3837374546 3838520983 :=
  profile_path Sparse.profile23

theorem million_score : score23 3838520983 = 1146440 :=
  jump_score Sparse.jump23 (by decide)

theorem earliest_source (s : Nat) (hs : 2 ≤ s)
    (h : Path 2 3 gate23 s 3838520983) : 3837374546 ≤ s :=
  jump_source Sparse.jump23 (by decide) hs h

end IMark.Long.Rank.Turns
