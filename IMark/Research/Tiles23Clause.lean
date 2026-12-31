import IMark.Research.TilesClause
import IMark.Research.Floor23Clause

/-!
# Phase and auxiliary grade for subtractions two and three
-/

namespace IMark.Long.Tiles23

def gradeData : Floor.Lookup where
  width := 8
  den := fun i => [1,1,2,3,4,4,6,6][i]?.getD 1
  dist := fun i => [1,3,1,2,1,2,1,2][i]?.getD 1
  table := fun x => ((0x55557b55555552555555455355554955554655557e555255554355515556555655555655555559555555575255555d5553565556555555556757656269556156 : Nat) >>> (2*x)) % 4

def phaseData : Floor.Lookup where
  width := 3
  den := fun i => [1,1,2][i]?.getD 1
  dist := fun i => [1,2,1][i]?.getD 1
  table := fun x => ((0x423301 : Nat) >>> (4*x)) % 16 % 5

/-- The extra row of denominator 18 is needed only for this test. -/
def diagram : Floor.Diagram := { Floor23.config with useRow := fun _ => true }

def config : Floor.Monitor := ⟨diagram,gradeData,phaseData⟩

theorem valid : config.Valid := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · refine ⟨Floor23.valid.row,Floor23.valid.small,?_⟩
    decide +kernel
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
end IMark.Long.Tiles23
