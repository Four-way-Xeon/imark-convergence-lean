import IMark.LongCheck
import Lean.Elab.Term

/-! Candidate data only. Every output bit used by the proof is checked. -/

namespace IMark.Long

open Blocks

/-- Assemble a numeral with a balanced tree of shifts. -/
private def pack (xs : Array Bool) (i : Nat) : Nat → Nat
  | 0 => if xs[i]?.getD false then 1 else 0
  | k+1 =>
    if i ≥ xs.size then 0
    else
      let w := 2 ^ k
      pack xs i k ||| (pack xs (i+w) k <<< w)

private def bits (xs : Array Bool) : Nat := pack xs 0 (xs.size.log2 + 1)

private def missing (u v i : Nat) (ds : Bool) (xs : Array Bool) : Bool :=
  !(ds || (i ≥ u && xs[i-u]?.getD false) || (i ≥ v && xs[i-v]?.getD false))

def make (u v a n : Nat) : Array Bool × Nat × Nat := Id.run do
  let limit := (a+n+2*width-1) / (2*width) * width
  let mut z : Array Bool := Array.emptyWithCapacity limit
  let mut x : Array Bool := Array.emptyWithCapacity n
  let mut y : Array Bool := Array.emptyWithCapacity n
  for i in [:limit] do
    let ds := i > 0 && ((i % 2 == 0 && z[i/2]?.getD false) ||
      (i % 3 == 0 && z[i/3]?.getD false))
    z := z.push (missing u v i ds z)
  for j in [:n] do
    let i := a+j
    let ds := i > 0 && ((i % 2 == 0 && z[i/2]?.getD false) ||
      (i % 3 == 0 && z[i/3]?.getD false))
    x := x.push (if j < v then true else missing u v j ds x)
    y := y.push (if j < v then false else missing u v j ds y)
  return (z, bits x, bits y)

/-- A tree of small literals keeps decimal conversion inexpensive
when the Lean environment is exported to independent checkers. -/
private def literal (xs : Array Bool) (i : Nat) : Nat → Lean.Expr
  | 0 => Lean.mkRawNatLit (pack xs i 12)
  | k+1 =>
    if i ≥ xs.size then Lean.mkRawNatLit 0
    else
      let width := 4096 * 2^k
      let lo := literal xs i k
      let hi := literal xs (i+width) k
      Lean.mkApp2 (Lean.mkConst ``Nat.lor) lo
        (Lean.mkApp2 (Lean.mkConst ``Nat.shiftLeft) hi (Lean.mkRawNatLit width))

open Lean Elab Term in
elab "witness% " u:num v:num " from " a:num " length " n:num : term => do
  let (z, x, y) := make u.getNat v.getNat a.getNat n.getNat
  let blocks := (List.range (z.size / width)).map fun j =>
    let i := j * width
    let lo := literal z i 3
    let hi := literal z (i + 32768) 2
    Lean.mkApp2 (Lean.mkConst ``Nat.lor) lo
      (Lean.mkApp2 (Lean.mkConst ``Nat.shiftLeft) hi (Lean.mkRawNatLit 32768))
  let plane ← Lean.Meta.mkListLit (Lean.mkConst ``Nat) blocks
  Lean.Meta.mkAppM ``Prod.mk #[plane, toExpr (x, y)]

theorem certified {u v a n L : Nat} (t : List Nat × Nat × Nat)
    (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (hp : 0 < n)
    (hw : v ≤ width) (hn : n ≤ width) (hm : a+n ≤ 2 * (width * L))
    (h : check u v a n L (fun j => t.1[j]?.getD 0) t.2.1 t.2.2 = true) :
    ∀ c, PaperBound u v c → n ≤ c :=
  lower hu hv ha hp hw hn hm h

end IMark.Long
