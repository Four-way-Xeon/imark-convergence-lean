import IMark.Research.TilesClause
import IMark.Research.Floor14Clause

/-!
# Phase and auxiliary grade for subtractions one and four
-/

namespace IMark.Long.Tiles14

def gradeData : Floor.Lookup where
  width := 10
  den := fun i => [1,1,1,2,2,2,6,6,9,12][i]?.getD 1
  dist := fun i => [1,3,4,1,2,3,1,3,1,1][i]?.getD 1
  table := fun x => ((0x55555555555555555555555555545655555555555555555555555566595555655555555555555555555555955915569d5555555555675555555555665947565955555555555555555555555555545555555555555555555555555526596555665555555555555555555555955915559d555555555567555555555566595756595555555555555555555555595954565955555555555555455555556459655565555555555555555555555596555556595555555555565555555555665956566955555555555555555555559959545459555555555555554555555524596554645555555555555555555555965555555d5555555555565456555555665956556a : Nat) >>> (2*x)) % 4

def phaseData : Floor.Lookup where
  width := 3
  den := fun i => [1,1,2][i]?.getD 1
  dist := fun i => [1,2,3][i]?.getD 1
  table := fun x => ((0x1120340 : Nat) >>> (4*x)) % 16 % 5

abbrev diagram := Floor14.config

def config : Floor.Monitor := ⟨diagram,gradeData,phaseData⟩

theorem valid : config.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact Floor14.valid
  · unfold Floor.Lookup.Valid
    decide +kernel
  · unfold Floor.Lookup.Valid
    decide +kernel
  · intro z
    exact Nat.mod_lt _ (by decide)
  · decide +kernel
  · decide +kernel

theorem short (z : Nat) : config.seed.table z < 5 := Nat.mod_lt _ (by decide)

namespace Local

def input := Tiles.Test.input config

end Local
end IMark.Long.Tiles14
