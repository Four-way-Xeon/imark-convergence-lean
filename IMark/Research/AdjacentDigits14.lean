import IMark.Research.SparseRay14
import IMark.Research.NestedDigitSearch

/-! Division facts immediately before the first game's long delay. -/

namespace IMark.Long.Sparse.Adjacent14

structure Digits (n : Nat) : Prop where
  nine : 1 ∈ divValues 1 4 (n+9)
  eleven : 0 ∈ divValues 1 4 (n+11)
  thirteen : 0 ∉ divValues 1 4 (n+13)
  fifteen : 0 ∉ divValues 1 4 (n+15)
  sixteen : 1 ∉ divValues 1 4 (n+16)
  seventeen : 1 ∉ divValues 1 4 (n+17)
  nineteen : 1 ∉ divValues 1 4 (n+19)
  twentyOne : 0 ∈ divValues 1 4 (n+21)
  twentyThree : 0 ∉ divValues 1 4 (n+23)
  half : value 1 4 ((n+25)/2) = 0
  third : value 1 4 ((n+25)/3) = 0
  twentySeven : 1 ∈ divValues 1 4 (n+27)
  twentyEight : 0 ∉ divValues 1 4 (n+28)
  twentyNine : 1 ∉ divValues 1 4 (n+29)

open Lean DigitSearch

private def query : Query :=
  ⟨1,4,#[72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2],40,16⟩

open Lean.Elab.Term in
elab "adjacentDigits14% " n:num : term => do
  let m := n.getNat
  let .ok s := saturate query m (← initial query m) | throwError "inconsistent window"
  let mut args := #[mkRawNatLit m]
  for (i,j,b) in #[(9,1,true),(11,0,true),(13,0,false),(15,0,false),
      (16,1,false),(17,1,false),(19,1,false),(21,0,true),(23,0,false)] do
    let some (z,h) := DigitSearch.gates query s (m+i) j | throwError "undetermined gate {i}"
    unless b == z do throwError "incorrect expected gate {i}"
    args := args.push h
  for d in [2,3] do
    let some (true,h) := s.get? (2*((m+25)/d)) | throwError "missing zero at divisor {d}"
    args := args.push h
  for (i,j,b) in #[(27,1,true),(28,0,false),(29,1,false)] do
    let some (z,h) := DigitSearch.gates query s (m+i) j | throwError "undetermined gate {i}"
    unless b == z do throwError "incorrect expected gate {i}"
    args := args.push h
  return mkAppN (mkConst ``Digits.mk) args

end IMark.Long.Sparse.Adjacent14
