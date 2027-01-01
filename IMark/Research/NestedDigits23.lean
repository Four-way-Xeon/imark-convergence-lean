import IMark.Research.SparseRay23
import IMark.Research.NestedDigitSearch

/-!
# Division facts at the short end of a projected gap

Use small slices of the previously checked quotient windows. Propagate
the tests for values zero and one in both directions. One split on a
single value-one test closes the otherwise undetermined branch.
The search returns ordinary proof terms built from Sparse.Facts.
-/

namespace IMark.Long.Sparse.Nested

open Facts

structure Digits (n : Nat) : Prop where
  eight : 1 ∈ divValues 2 3 (n+8)
  nine : 1 ∈ divValues 2 3 (n+9)
  ten : 1 ∉ divValues 2 3 (n+10)
  twelve : 1 ∉ divValues 2 3 (n+12)
  fifteen : 0 ∈ divValues 2 3 (n+15)
  sixteen : 0 ∉ divValues 2 3 (n+16)
  eighteen : 1 ∉ divValues 2 3 (n+18)
  twenty : 0 ∈ divValues 2 3 (n+20)
  twentyOne : 0 ∉ divValues 2 3 (n+21)
  twentyTwo : 0 ∈ divValues 2 3 (n+22)
  half : value 2 3 ((n+24)/2) = 1
  third : value 2 3 ((n+24)/3) = 1
  twentySix : 0 ∉ divValues 2 3 (n+26)
  twentySeven : 1 ∉ divValues 2 3 (n+27)

open Lean DigitSearch

private def query : Query :=
  ⟨2,3,#[1296,1152,648,576,432,384,324,288,216,192,144,108,96,48,36,24,18,16,12,9,8,6,4,3,2],
    50,14⟩

open Lean.Elab.Term in
elab "nestedDigits23% " n:num : term => do
  let m := n.getNat
  let .ok t := saturate query m (← initial query m) | throwError "inconsistent window"
  let s := t.insert (2*(m/2+5)+1) (false,← DigitSearch.eliminate query m t (2*(m/2+5)+1) (2*(m/4-14)+1))
  let mut args := #[mkRawNatLit m]
  for (i,j,b) in #[(8,1,true),(9,1,true),(10,1,false),(12,1,false),
      (15,0,true),(16,0,false),(18,1,false),(20,0,true),(21,0,false),(22,0,true)] do
    let some (z,h) := DigitSearch.gates query s (m+i) j | throwError "undetermined gate {i}"
    unless b == z do throwError "incorrect expected gate {i}"
    args := args.push h
  for d in [2,3] do
    let some (true,h) := s.get? (2*((m+24)/d)+1) | throwError "missing one at divisor {d}"
    args := args.push h
  for (i,j) in [(26,0),(27,1)] do
    let some (false,h) := DigitSearch.gates query s (m+i) j | throwError "missing exclusion at {i}"
    args := args.push h
  return mkAppN (mkConst ``Digits.mk) args

end IMark.Long.Sparse.Nested
