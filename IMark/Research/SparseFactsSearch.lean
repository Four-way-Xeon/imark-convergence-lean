import IMark.Research.SparseFacts
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma

/-!
# Deriving a few numerical division options

The input consists of previously proved `Known` windows. Their names are
immaterial. The generator inspects the types of the available theorems and
uses their proofs as arguments. The finite search ranges below are hints.
If an option cannot be determined, the generator leaves it unknown.
-/

namespace IMark.Long.Sparse.Facts

structure Around14 (m : Nat) : Prop where
  earlier : 1 ∈ divValues 1 4 (m-11)
  ten : 1 ∉ divValues 1 4 (m-10)
  five : 1 ∉ divValues 1 4 (m-5)
  plus2 : 1 ∈ divValues 1 4 (m+2)
  plus5 : 0 ∉ divValues 1 4 (m+5)
  plus7 : 0 ∈ divValues 1 4 (m+7)
  plus8 : 0 ∈ divValues 1 4 (m+8)
  plus9 : 1 ∈ divValues 1 4 (m+9)

structure Around23 (m : Nat) : Prop where
  nineteen : 0 ∈ divValues 2 3 (m-19)
  seventeen : 0 ∉ divValues 2 3 (m-17)
  sixteen : 0 ∈ divValues 2 3 (m-16)
  fifteen : 0 ∉ divValues 2 3 (m-15)
  seven : 0 ∉ divValues 2 3 (m-7)
  sevenOne : 1 ∉ divValues 2 3 (m-7)
  plus5 : 0 ∉ divValues 2 3 (m+5)
  plus8 : 1 ∈ divValues 2 3 (m+8)
  plus9 : 0 ∉ divValues 2 3 (m+9)
  plus11 : 1 ∉ divValues 2 3 (m+11)

structure Mixed23 (m : Nat) : Prop where
  sixteen : 0 ∈ divValues 2 3 (m-16)
  thirteen : 0 ∉ divValues 2 3 (m-13)
  ten : 1 ∈ divValues 2 3 (m-10)
  seven : 1 ∉ divValues 2 3 (m-7)
  five : 1 ∈ divValues 2 3 (m-5)
  three : 1 ∉ divValues 2 3 (m-3)
  one : 1 ∉ divValues 2 3 (m-1)
  plus5 : 0 ∉ divValues 2 3 (m+5)

open Lean

private abbrev Data := Std.HashMap Nat (Bool × Expr)

private structure Source where
  first : Nat
  stop : Nat
  skip : Nat
  bits : Expr
  window : Expr
  proof : Expr
  deriving Inhabited

/-- Inspect the public type of each proof, without reference to any
particular generated name or to a position in a declaration list. -/
private def sources (u v m : Nat) : MetaM (Array Source) := do
  let mut out := #[]
  for (name,info) in (← getEnv).constants.toList do
    let ty := info.type
    unless ty.isAppOfArity ``Known 3 do continue
    unless ty.getAppArgs[0]!.rawNatLit? == some u &&
      ty.getAppArgs[1]!.rawNatLit? == some v do continue
    let w := ty.appArg!
    unless w.isAppOfArity ``Line.out 1 do continue
    let l := w.appArg!.getAppArgs
    unless l.size == 7 do continue
    let some a := l[0]!.rawNatLit? | continue
    let some n := l[1]!.rawNatLit? | continue
    let some r := l[2]!.rawNatLit? | continue
    if a+n < m/3000000 || a > m then continue
    out := out.push ⟨a+r,a+n,r,l[3]!,w,mkConst name⟩
  return out

private def unpack (e : Expr) : Nat → MetaM Nat
  | 0 => throwError "malformed bit tree"
  | fuel+1 => do
    if let some x := e.rawNatLit? then return x
    if e.isAppOfArity ``Nat.lor 2 then
      return (← unpack e.appFn!.appArg! fuel) ||| (← unpack e.appArg! fuel)
    if e.isAppOfArity ``Nat.shiftLeft 2 then
      let some k := e.appArg!.rawNatLit? | throwError "nonliteral bit count"
      return (← unpack e.appFn!.appArg! fuel) <<< k
    throwError "unrecognized bit tree"

private def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def bool (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)

private def app (n : Name) (xs : Array Nat) (proofs : Array Expr) : Expr :=
  mkAppN (mkConst n) ((xs.map mkRawNatLit) ++ proofs)

/-- Only small pieces of the large numerical words are needed again. -/
private def slice (u v a b : Nat) (p : Source) : MetaM (Nat × Expr × Expr) := do
  let n := b-a
  let value := ((← unpack p.bits 64) >>> (p.skip+(a-p.first))) &&& ((1 <<< n)-1)
  let w := app ``Window.mk #[a,n,value] #[]
  let ty := app ``Known #[u,v] #[w]
  let body := app ``cut #[u,v,a,n,value] #[p.window,p.proof,yes]
  let name ← Meta.mkAuxLemma [] ty body (kind? := some `slice) (cache := false)
  return (value,w,mkConst name)

/-- A division can be certified by one positive witness or by exclusion
of both possible values. A missing fact never counts as an exclusion. -/
private def gate (u v x j : Nat) (table : Data) : Option (Bool × Expr) := do
  let mut no := #[]
  for d in [2,3] do
    if x%d != 0 then
      no := no.push (app ``skip #[u,v,x,j,d] #[yes])
    else if let some (b,h) := table.get? (x/d) then
      if b then return (true,app ``openGate #[u,v,x,j,d] #[yes,h])
      no := no.push (app ``away #[u,v,x,j,d] #[h])
  if no.size == 2 then return (false,app ``closed #[u,v,x,j] no)
  none

private def inferFact (u v x j : Nat) (table : Data) (nz : Option Expr) :
    Option (Bool × Expr) := do
  for y in [x-u,x-v,x/2,x/3] do
    unless y == x-u || y == x-v || 2*y == x || 3*y == x do continue
    if let some (true,h) := table.get? y then
      return (false,app ``follower #[u,v,x,j,y] #[yes,h])
  let (false,h₁) ← table.get? (x-u) | none
  let (false,h₂) ← table.get? (x-v) | none
  let (false,h₃) ← gate u v x j table | none
  if j == 0 then return (true,app ``zero #[u,v,x] #[yes,h₁,h₂,h₃])
  let hx ← nz
  return (true,app ``one #[u,v,x] #[yes,hx,h₁,h₂,h₃])

private def add (table : Data) (u v x j : Nat) (claim : Option (Bool × Expr)) :
    MetaM Data := do
  let some (b,h) := claim | return table
  let ty := app ``Fact #[u,v,x,j] #[bool b]
  let name ← Meta.mkAuxLemma [] ty h (kind? := some `digit) (cache := false)
  return table.insert x (b,mkConst name)

private def collect (u v m top : Nat) (ranges : Array (Nat × Nat)) :
    MetaM (Data × Data) := do
  let pieces ← sources u v m
  let mut zeroes := {}
  let mut ones := {}
  for (d,w) in ranges do
    let a := m/d-w
    let b := (m+top)/d+1
    let some p := pieces.find? (fun t => t.first ≤ a && m/d < t.stop) |
      throwError "no certified zero window at divisor {d}"
    let endKnown := min b p.stop
    let (bits,window,pf) ← slice u v a endKnown p
    for i in [:b-a] do
      let x := a+i
      if x < endKnown then
        let bit := bits.testBit i
        let proof := app ``read #[u,v,x] #[bool bit,window,pf,yes]
        zeroes := zeroes.insert x (bit,proof)
      else
        zeroes ← add zeroes u v x 0 (inferFact u v x 0 zeroes none)
      match zeroes.get? x with
      | some (true,h) => ones := ones.insert x (false,app ``occupied #[u,v,x] #[h])
      | some (false,h) => ones ← add ones u v x 1 (inferFact u v x 1 ones (some h))
      | none => pure ()
  return (zeroes,ones)

private def spans14 : Array (Nat × Nat) := #[
   (576,105), (432,128), (288,203), (144,398), (96,228), (72,279), (54,32),
   (48,456), (36,32), (27,32), (24,851), (18,45), (16,32), (12,58),
   (9,71), (8,32), (6,125), (4,32), (3,193), (2,32)]

private def spans23 : Array (Nat × Nat) := #[
   (2239488,32), (746496,32), (559872,32), (373248,48), (279936,55), (248832,32), (186624,90),
   (139968,32), (124416,34), (93312,175), (69984,32), (62208,62), (46656,312), (34992,32),
   (31104,470), (23328,32), (17496,32), (15552,946), (10368,372), (7776,1853), (5832,32),
   (5184,2785), (3888,32), (2592,5564), (1944,32), (1728,32), (1296,32), (864,32),
   (648,32), (576,32), (432,35), (288,32), (216,79), (162,32), (144,96),
   (108,133), (96,86), (72,201), (54,193), (48,180), (36,408), (24,581),
   (18,767), (12,1170), (9,32), (6,2315), (4,32), (3,32), (2,32)]

private def gates (u v m top : Nat) (ranges : Array (Nat × Nat))
    (requests : Array (Nat × Nat × Bool)) (constructor : Name) : MetaM Expr := do
  let (zeroes,ones) ← collect u v m top ranges
  let mut args := #[mkRawNatLit m]
  for (x,j,b) in requests do
    let some (z,h) := gate u v x j (if j = 0 then zeroes else ones) |
      throwError "undetermined division option {j} at {x}"
    unless z == b do throwError "incorrect division option {j} at {x}"
    args := args.push h
  return mkAppN (mkConst constructor) args

open Lean.Elab.Term in
elab "around14% " m:num : term => do
  let x := m.getNat
  gates 1 4 x 9 spans14 #[
    (x-11,1,true), (x-10,1,false), (x-5,1,false), (x+2,1,true),
    (x+5,0,false), (x+7,0,true), (x+8,0,true), (x+9,1,true)] ``Around14.mk

open Lean.Elab.Term in
elab "around23% " m:num : term => do
  let x := m.getNat
  gates 2 3 x 11 spans23 #[
    (x-19,0,true), (x-17,0,false), (x-16,0,true), (x-15,0,false),
    (x-7,0,false), (x-7,1,false), (x+5,0,false), (x+8,1,true),
    (x+9,0,false), (x+11,1,false)] ``Around23.mk

open Lean.Elab.Term in
elab "mixed23% " m:num : term => do
  let x := m.getNat
  let ranges := #[ (72,32), (36,32), (18,32), (9,32), (6,32), (4,32), (3,32), (2,32)]
  gates 2 3 x 5 ranges #[
    (x-16,0,true), (x-13,0,false), (x-10,1,true), (x-7,1,false),
    (x-5,1,true), (x-3,1,false), (x-1,1,false), (x+5,0,false)] ``Mixed23.mk

end IMark.Long.Sparse.Facts
