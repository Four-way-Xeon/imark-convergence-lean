import IMark.Research.Transfer14FrontEightClause

/-!
# Short instruction addresses for the propagation test

Each recurrence row uses at most 531 columns with six clause numbers.
After row 54 only the three clauses about the origin are needed. This
leaves room for the shared lemmas and all signed pivots in 18 bits.
-/

namespace IMark.Long.Train.Eight

open Rank.Transfer.Check

def short : Coding := ⟨0x10000,0x40000,176100,0x30000⟩

def packed (t : Nat) : Clause :=
  let r := (t-1)/3200
  part 2 (if r < 55 then r else 64) (((t-1)%3200)/6) (((t-1)%3200)%6)

theorem packed_ok {f : Env} (h : ∀ r i j, Holds f (part 2 r i j)) :
    ∀ t, Holds f (packed t) := fun _ => h _ _ _

end IMark.Long.Train.Eight
