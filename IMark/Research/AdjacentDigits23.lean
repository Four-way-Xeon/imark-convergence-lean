import IMark.Research.SparseRay23
import IMark.Research.NestedDigitSearch

/-!
# Recovering the third-quotient history before rayStart

The old true zero window on the third-quotient line starts five heaps
before the target. To settle the numerical value at the target we
extend three lines, working from denominator 27 to 9 to 3. All other
inputs are slices of the earlier checked graph. Each line, including
its eight initial histories, is checked by Line.sound.
-/

namespace IMark.Long.Sparse.Adjacent23

structure Digits (n : Nat) : Prop where
  five : 1 ∈ divValues 2 3 (n+5)
  seven : 1 ∈ divValues 2 3 (n+7)
  nine : 1 ∉ divValues 2 3 (n+9)
  seventeen : 1 ∈ divValues 2 3 (n+17)
  eighteen : 1 ∈ divValues 2 3 (n+18)
  half : value 2 3 ((n+15)/2) = 0
  thirdBack : value 2 3 (n/3-3) = 1
  thirdPrev : value 2 3 (n/3-2) = 0
  thirdNext : value 2 3 (n/3+3) = 0
  sixthBack : value 2 3 (n/6-2) = 0
  sixthPrev : value 2 3 (n/6-1) = 0
  ninth : value 2 3 (n/9+2) = 1
  twelfth : value 2 3 (n/12+1) = 1

private theorem extend (l : Line) (p q : Window) (hp : Known 2 3 p) (hq : Known 2 3 q)
    (h : l.check 2 3 p q = true) : Known 2 3 l.out :=
  l.sound (by decide) (by decide) hp hq h

open Lean DigitSearch

private def query : Query :=
  ⟨2,3,#[576,512,486,432,384,324,288,256,243,216,192,162,144,128,108,96,81,72,64,54,48,36,32,27,24,18,16,12,9,8,6,4,3,2],160,14⟩

/-- For a long run process two halves, overlapping by three history bits. -/
private def emit (g s n : Nat) : Nat → Nat
  | 0 => Id.run do
    let mut x := s
    for i in [3:n] do
      if !(g.testBit i || x.testBit (i-2) || x.testBit (i-3)) then x := x ||| (1 <<< i)
    return x
  | k+1 =>
    let w := 64 <<< k
    if n ≤ w then emit g s n k else
      let x := emit (g &&& ((1 <<< w)-1)) s w k
      let y := emit (g >>> (w-3)) (x >>> (w-3)) (n-(w-3)) k
      x ||| (y <<< (w-3))

private def tree (x : Nat) : Nat → Expr
  | 0 => mkRawNatLit x
  | k+1 =>
    let w := 4096 <<< k
    mkApp2 (mkConst ``Nat.lor) (tree (x &&& ((1 <<< w)-1)) k)
      (mkApp2 (mkConst ``Nat.shiftLeft) (tree (x >>> w) k) (mkRawNatLit w))

private def derive (m d back skip : Nat) (p q : Source) : MetaM Source := do
  let a := m/d-back
  let n := back+14
  let g := signals a n p.data q.data
  let x := emit g 0 n (n.log2+1-6)
  let rows ← Meta.mkListLit (mkConst ``Nat) ((List.range 8).map fun s =>
    mkRawNatLit (emit (g &&& 65535) s (skip+3) 0))
  let l := mkApp7 (mkConst ``Line.mk) (mkRawNatLit a) (mkRawNatLit n) (mkRawNatLit skip)
    (tree x (n.log2+1-12)) rows (mkRawNatLit 0) (mkRawNatLit 0)
  let w := mkApp (mkConst ``Line.out) l
  let goal := DigitSearch.build ``Known #[2,3] #[w]
  let yes := mkApp2 (mkConst ``Eq.refl [Level.succ .zero])
    (mkConst ``Bool) (mkConst ``Bool.true)
  let body := mkApp6 (mkConst ``extend) l p.window q.window p.proof q.proof yes
  let pf ← Meta.mkAuxLemma [] goal body (kind? := some `extended) (cache := false)
  return ⟨⟨a+skip,n-skip,x >>> skip⟩,w,mkConst pf⟩

private def extended (m : Nat) : MetaM Table := do
  let inputs ← sources query m
  let mut rows := Std.HashMap.ofList inputs.toList
  for (d,back,skip) in #[(27,27552,8),(9,82634,8),(3,247873,11)] do
    let some p := rows.get? (2*d) | throwError "missing half input at {d}"
    let some q := rows.get? (3*d) | throwError "missing third input at {d}"
    rows := rows.insert d (← derive m d back skip p q)
  seed query m rows.toArray

open Lean.Elab.Term in
elab "adjacentDigits23% " n:num : term => do
  let m := n.getNat
  let .ok s := saturate query m (← extended m) | throwError "inconsistent window"
  let mut args := #[mkRawNatLit m]
  for (i,b) in #[(5,true),(7,true),(9,false),(17,true),(18,true)] do
    let some (z,h) := DigitSearch.gates query s (m+i) 1 | throwError "undetermined gate {i}"
    unless b == z do throwError "incorrect expected gate {i}"
    args := args.push h
  for (x,j) in #[((m+15)/2,0),(m/3-3,1),(m/3-2,0),(m/3+3,0),
      (m/6-2,0),(m/6-1,0),(m/9+2,1),(m/12+1,1)] do
    let some (true,h) := s.get? (2*x+j) | throwError "missing value {j} at {x}"
    args := args.push h
  return mkAppN (mkConst ``Digits.mk) args

end IMark.Long.Sparse.Adjacent23
