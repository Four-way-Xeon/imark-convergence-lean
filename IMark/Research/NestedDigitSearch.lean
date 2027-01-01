import IMark.Research.SparseFacts
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma

/-!
# Proof-producing propagation of zero and one tests

Each query concerns a small region of previously certified quotient
windows. Positive and negative facts propagate in both directions.
The search returns ordinary proof terms built from Sparse.Facts.
A missing bit stays unknown.
-/

namespace IMark.Long.Sparse.DigitSearch

open Facts

structure Query where
  u : Nat
  v : Nat
  levels : Array Nat
  before : Nat
  after : Nat

/-- Exclusion of a value between two positions is symmetric. -/
private theorem reverse (u v x j y k : Nat) (rule : Fact u v y k true → Fact u v x j false)
    (yes : Fact u v x j true) : Fact u v y k false :=
  fun h => rule h yes

/-- If the sole unsettled premise cannot be negative, it is positive. -/
private theorem necessary (u v x j y k : Nat) (rule : Fact u v y k false → Fact u v x j true)
    (no : Fact u v x j false) : Fact u v y k true :=
  Classical.byContradiction fun h => no (rule h)

private theorem clash (u v x j : Nat) (yes : Fact u v x j true)
    (no : Fact u v x j false) : False := no yes

private theorem casesAt (u v x j : Nat) (pos : Fact u v x j true → False)
    (neg : Fact u v x j false → False) : False := neg pos

open Lean

abbrev Table := Std.HashMap Nat (Bool × Expr)

def build (n : Name) (xs : Array Nat) (ps : Array Expr) : Expr :=
  mkAppN (mkConst n) ((xs.map mkRawNatLit) ++ ps)

private def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def bool (b : Bool) := mkConst (if b then ``Bool.true else ``Bool.false)

private def fact (z : Query) (q : Nat) (b : Bool) := build ``Fact #[z.u,z.v,q/2,q%2] #[bool b]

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

/-- A certified window, with its data for search and terms for checking. -/
structure Source where
  data : Window
  window : Expr
  proof : Expr
  deriving Inhabited

/-- The labels of the old proofs play no role. The type gives the
window coordinates and the game. -/
def sources (z : Query) (n : Nat) : MetaM (Array (Nat × Source)) := do
  let mut out := #[]
  for (name,info) in (← getEnv).constants.toList do
    let ty := info.type
    unless ty.isAppOfArity ``Known 3 do continue
    unless ty.getAppArgs[0]!.rawNatLit? == some z.u &&
      ty.getAppArgs[1]!.rawNatLit? == some z.v do continue
    let w := ty.appArg!
    unless w.isAppOfArity ``Line.out 1 do continue
    let l := w.appArg!.getAppArgs
    unless l.size == 7 do continue
    let some a := l[0]!.rawNatLit? | continue
    let some m := l[1]!.rawNatLit? | continue
    let some r := l[2]!.rawNatLit? | continue
    let d := n/(a+m)+1
    unless z.levels.contains d && a+r ≤ n/d && n/d < a+m do continue
    let src : Source := ⟨⟨a+r,m-r,(← unpack l[3]! 64) >>> r⟩,w,mkConst name⟩
    out := out.push (d,src)
  return out

/-- Take a kernel-checked slice before reading individual cells. -/
def seed (z : Query) (n : Nat) (inputs : Array (Nat × Source)) : MetaM Table := do
  let mut out := {}
  for (d,src) in inputs do
    let a := src.data.start
    let first := max (n/d-z.before) a
    let size := min (n/d+z.after) (a+src.data.size)-first
    let bits := (src.data.bits >>> (first-a)) &&& (2^size-1)
    let part := build ``Window.mk #[first,size,bits] #[]
    let goal := build ``Known #[z.u,z.v] #[part]
    let body := build ``Facts.cut #[z.u,z.v,first,size,bits] #[src.window,src.proof,yes]
    let pf ← Meta.mkAuxLemma [] goal body (kind? := some `cut) (cache := false)
    for i in [:size] do
      let x := first+i
      let b := bits.testBit i
      out := out.insert (2*x) (b,build ``Facts.read #[z.u,z.v,x] #[bool b,part,mkConst pf,yes])
  return out

def initial (z : Query) (n : Nat) : MetaM Table := do
  seed z n (← sources z n)

/-- Atom 2x+j tests the value j at heap x. -/
private def options (z : Query) (q : Nat) : Array Nat := Id.run do
  let x := q/2
  let j := q%2
  let mut a := #[2*(x-z.u)+j,2*(x-z.v)+j]
  if j == 1 then a := a.push (2*x)
  for d in [2,3] do
    if x%d == 0 then a := a.push (2*(x/d)+j)
  return a

private def excludes (z : Query) (q s : Nat) : Expr :=
  if s/2 = q/2 then build ``occupied #[z.u,z.v,q/2] #[]
  else build ``follower #[z.u,z.v,q/2,q%2,s/2] #[yes]

def gates (z : Query) (t : Table) (x j : Nat) : Option (Bool × Expr) := do
  let mut no := #[]
  for d in [2,3] do
    if x%d != 0 then
      no := no.push (build ``skip #[z.u,z.v,x,j,d] #[yes])
    else if let some (b,h) := t.get? (2*(x/d)+j) then
      if b then return (true,build ``openGate #[z.u,z.v,x,j,d] #[yes,h])
      no := no.push (build ``away #[z.u,z.v,x,j,d] #[h])
  guard (no.size == 2)
  return (false,build ``closed #[z.u,z.v,x,j] no)

private def force (z : Query) (t : Table) (q : Nat) : Option Expr := do
  let x := q/2
  let j := q%2
  let (false,hu) ← t.get? (2*(x-z.u)+j) | none
  let (false,hv) ← t.get? (2*(x-z.v)+j) | none
  let (false,hd) ← gates z t x j | none
  if j == 0 then return build ``zero #[z.u,z.v,x] #[yes,hu,hv,hd]
  let (false,nz) ← t.get? (2*x) | none
  return build ``one #[z.u,z.v,x] #[yes,nz,hu,hv,hd]

private def step (z : Query) (t : Table) (q : Nat) : Except Expr Table := do
  let here := t.get? q
  let mut unknown := #[]
  for s in options z q do
    match t.get? s with
    | none => unknown := unknown.push s
    | some (false,_) => pure ()
    | some (true,h) =>
      if let some (false,_) := here then return t
      let no := mkApp (excludes z q s) h
      if let some (true,p) := here then throw (build ``clash #[z.u,z.v,q/2,q%2] #[p,no])
      return t.insert q (false,no)
  if let some (true,h) := here then
    let mut table := t
    for s in unknown do
      let no := build ``reverse #[z.u,z.v,q/2,q%2,s/2,s%2] #[excludes z q s,h]
      table := table.insert s (false,no)
    return table
  if unknown.isEmpty then
    let some h := force z t q | return t
    if let some (false,p) := here then throw (build ``clash #[z.u,z.v,q/2,q%2] #[h,p])
    return t.insert q (true,h)
  if let some (false,h) := here then
    if unknown.size == 1 then
      let s := unknown[0]!
      let some pf := force z (t.insert s (false,mkBVar 0)) q | return t
      let rule := mkLambda `no .default (fact z s false) pf
      let p := build ``necessary #[z.u,z.v,q/2,q%2,s/2,s%2] #[rule,h]
      return t.insert s (true,p)
  return t

def saturate (z : Query) (n : Nat) (init : Table) : Except Expr Table := do
  let mut t := init
  for _ in [:40] do
    let previous := t.size
    for d in z.levels do
      for j in [:2] do
        for i in [:z.before+z.after] do
          t ← step z t (2*(n/d-z.before+i)+j)
    if t.size == previous then break
  return t

/-- Rule out a single proposed positive atom q by splitting at atom s. -/
def eliminate (z : Query) (n : Nat) (t : Table) (q s : Nat) : MetaM Expr := do
  Meta.withLocalDeclD `assumeOne (fact z q true) fun h => do
    let branch (b : Bool) := Meta.withLocalDeclD `split (fact z s b) fun p => do
      match saturate z n ((t.insert q (true,h)).insert s (b,p)) with
      | .ok _ => throwError "incomplete local branch"
      | .error bad => Meta.mkLambdaFVars #[p] bad
    let contradiction := build ``casesAt #[z.u,z.v,s/2,s%2] #[← branch true,← branch false]
    Meta.mkLambdaFVars #[h] contradiction

end IMark.Long.Sparse.DigitSearch
