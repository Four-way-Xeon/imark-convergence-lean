import IMark

/-!
Regression tests. These compare executable programs by different routes.
The universal correctness proofs live in the imported modules.
-/

open IMark

private def games : List (Nat × List Nat × Nat) :=
  [(1,[2,3],10), (1,[2,4],5), (1,[2,5],10), (1,[3,4],14),
   (1,[3,5],13), (1,[4,5],18), (2,[2,3],14), (2,[3,4],18),
   (3,[2,3],24), (1,[2,3,5],12),
   -- The lcm bound, a case with shared factors and the rectangle bound.
   (1,[2,3,4,6,12],37), (6,[4,5],744), (6,[2,5],348)]

private def checkSmall : IO Unit := do
  let n := 1201
  for (s,D,c) in games do
    let xs := table s D n
    for i in [0,1,2,3,4,7,10,11,12,13,17,18,23,24,25,31,37,60,99,127,252,411,997,1200] do
      unless Fast.eval s D c i == xs[i]?.getD 9 do
        throw (IO.userError s!"mismatch at heap {i} for {s} {D}")
  IO.println "All small-heap comparisons passed."

private def checkPair : IO Unit := do
  let mut a : Array Nat := #[]
  for m in [:5000] do
    let v := mex ((Pair.moves m).map fun q => a[q]?.getD 9)
    unless v == Pair.value m do throw (IO.userError s!"formula mismatch at {m}")
    a := a.push v
  IO.println "Two-subtraction formula agrees with ordinary play on heaps 0 through 4999."

private def checkPublished : IO Unit := do
  -- First column of Table 2 of Nivasch–Rubinstein, arXiv:2503.23196v1.
  for ((s,D,c),expected) in (games.take 6).zip [2,3,1,2,1,2] do
    let v := Fast.eval s D c (10^18)
    unless v == expected do throw (IO.userError s!"Table 2 mismatch for {D}")
  IO.println "All six published values at heap 10^18 agree."

def main : IO Unit := do
  checkSmall
  checkPair
  checkPublished
