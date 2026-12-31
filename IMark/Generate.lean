import IMark.Certificate
import Lean.Elab.Term

/-!
# Producing untrusted candidate bit planes

The elaborator below contributes **only two numerals**. An incorrect
guess here would just make the check in the theorem fail. The proof
does not invoke a native decision oracle.
-/

namespace IMark.Bits

/-- Compute candidate planes for the first n entries by ordinary play. -/
def makePlanes (s : Nat) (D : List Nat) (n : Nat) : Nat × Nat := Id.run do
  let a := table s D n
  let mut z := 0
  let mut o := 0
  for i in [:n] do
    match a[i]?.getD 2 with
    | 0 => z := z ||| (1 <<< i)
    | 1 => o := o ||| (1 <<< i)
    | _ => pure ()
  return (z, o)

open Lean Elab Term in
/-- A literal certificate for the witness with bound c and start a. -/
elab "planes% " s:num " [" ds:num,* "] " c:num " at " a:num : term => do
  let D := ds.getElems.toList.map (·.getNat)
  let n := (a.getNat + (c.getNat - 1)) / 2 + 1
  return toExpr (makePlanes s.getNat D n)

end IMark.Bits
