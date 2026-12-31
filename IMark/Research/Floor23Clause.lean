import IMark.Research.FloorPairClause

/-!
# The second game's score at a 72-heap cut

The rows have denominators 1,2,3,4,6,8,9,12. Each of the 1024
ten-bit addresses indexes a three-bit entry in the table, low address first.
-/

namespace IMark.Long.Floor23

def denominator : Nat → Nat
  | 0 | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 | 5 => 4
  | 6 => 6
  | 7 => 8
  | 8 => 9
  | _ => 12

def distance (i : Nat) := if i = 1 ∨ i = 5 ∨ i = 8 then 2 else 1

def table (x : Nat) : Nat :=
  ((0x24924924924924924924924924204826704725104924704e24924924924924924924924924b64d2630cd26b04826e00a25824926324924924924924924204824704725904925704e24304d26320d24924924924924a6492422c926b04826e00a24924924924924924924924926304e26705025104e24704824924924924924924924924926364d26300f26b04826e04a26624926324924924924924924204924705025904e25704826304d26320d24924924924924264924220f26b04826e04a24924924924924924924924924004924704024104e2472402492492492492492492492492486492622c92416692420ea25824924324925e24925f24924804924f04024904e24f24924004d27820d25906926322924864e2422ce2416712422f024924924924924924924924925004b24705025904e24704024924924924924924924924926464926020f2516692420ea25b24924124925e24925f24925004924705024904e24704927c04d27820d26106926422924264e24020f2516712422f1 : Nat) >>> (3*x)) % 8

def config : Floor.Diagram :=
  ⟨2,3,fun d => decide (d ≤ 12),denominator,distance,table⟩

theorem valid : config.Valid := by
  refine ⟨.inr ⟨rfl,rfl⟩,?_,?_⟩
  · intro z
    change table z < 10
    unfold table
    omega
  decide +kernel

abbrev score := config.score

/-- The tie-breaking grade takes two bits per entry. -/
def gradeData : Floor.Lookup where
  width := 10
  den := fun i => [1,1,2,3,4,4,6,8,9,12][i]?.getD 1
  dist := fun i => [1,2,1,1,1,2,1,1,2,1][i]?.getD 1
  table := fun x => ((0x555555555555555559145512591655155555555555555555555555165914550655555755555555555114511255165915511555465555555556565256591455065555555555555555571555185915551455555555555555555555550659145516555557555555555551155118551559145515554655555555525652465914551655555555555555555016511059155d9055555555555555555456565651555116555555555555555558165910591559955015584655155545545652565159515855555555555555555817511859155d1055555555555555555657544659555116575556555955555558165118591555155a15584655155645525650465959515a : Nat) >>> (2*x)) % 4

/-- The low bit represents the most recent predicted outcome. -/
def seedData : Floor.Lookup where
  width := 4
  den := fun i => [1,1,2,3][i]?.getD 1
  dist := fun i => [1,2,1,1][i]?.getD 1
  table := fun x => ((0x1003300410063 : Nat) >>> (4*x)) % 16

def monitor : Floor.Monitor := ⟨config,gradeData,seedData⟩

theorem ready : monitor.Valid := by
  refine ⟨valid,?_,?_,?_,?_,?_⟩
  · unfold Floor.Lookup.Valid
    decide +kernel
  · unfold Floor.Lookup.Valid
    decide +kernel
  · intro z
    exact Nat.mod_lt _ (by decide)
  · decide +kernel
  · decide +kernel

abbrev grade := gradeData.read config
abbrev seed := seedData.read config

namespace Local

def input := monitor.input

end Local
end IMark.Long.Floor23
