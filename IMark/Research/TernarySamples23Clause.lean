import IMark.Research.ThreeBridge23Clause

/-!
# Two tests on pairs of residue classes modulo 30

In the grid of ThreeBridge23 take b = 5m−2. Row 6 at column 24 is
the centre 60m. Each slot records a row and the column of the first
of two observations. True selects the offsets 12 and 22. False selects
the offsets 18 and 23.
-/

namespace IMark.Long.TernarySamples23.Local

open Rank.Transfer.Check ThreeBridge23.Local

def slot (s : Bool) (k : Nat) : Nat × Nat :=
  if s then
    if k=1 then (1,126)
    else if k=2 then (2,30)
    else if k=3 then (4,228)
    else if k=4 then (5,84)
    else (6,6)
  else
    if k=1 then (4,204)
    else if k=2 then (4,234)
    else if k=3 then (6,12)
    else (8,96)

def offset (s : Bool) := if s then 12 else 18

def gap (s : Bool) := if s then 10 else 5

def observe (s : Bool) (k : Nat) : Clause :=
  let p := slot s k
  pos (atom p.1 p.2) ||| pos (atom p.1 (p.2+gap s))

def input (s : Bool) (n : Nat) : Clause :=
  let i := n-1
  if i/4096 = 16 then
    if i%4096 = 0 then pos (atom 6 24) else observe s (i%4096)
  else rule (i/4096) (i/8%512) (i%8)

end IMark.Long.TernarySamples23.Local
