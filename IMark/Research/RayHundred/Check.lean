import IMark.Research.Sparse
import Lean.Elab.Term
import Lean.Meta.Tactic.AuxLemma

/-!
# Sparse certificates for a list of well-separated extra zeros

The interval search adapts the packed quotient search of SparsePacked.
Requests are now individual heaps, with a common cache over each batch.
The first pass keeps a little slack to serve nearby requests. The reverse
pass trims each interval before submitting it to the sparse checker.

Only the target heap indices are stored in the source files. Each row
of the generated proof graph is a kernel-checked declaration of Known.
The block theorem reads a verified bit, checks its residue class and
both ends of the prescribed slot, and records the resulting witness.
Neither the search nor the choice of indices is part of the trusted base.
-/

namespace IMark.Long.Sparse.RayHundred

private def cutoff : Nat := 98304

private structure Cell where
  start : Nat
  skip : Nat
  size : Nat
  bits : Nat
  deriving Inhabited

private def Cell.out (c : Cell) : Window :=
  ⟨c.start+c.skip,c.size-c.skip,c.bits >>> c.skip⟩

private abbrev Cache := Std.HashMap Nat Cell

private def pack (x : Array Bool) (i : Nat) : Nat → Nat
  | 0 => if x[i]?.getD false then 1 else 0
  | k+1 =>
    if i ≥ x.size then 0
    else
      let w := 2^k
      pack x i k ||| (pack x (i+w) k <<< w)

private def origin (u v n : Nat) : Cell := Id.run do
  let mut x := Array.emptyWithCapacity n
  for i in [:n] do
    let h := i > 0 && ((i%2 == 0 && x[i/2]?.getD false) || (i%3 == 0 && x[i/3]?.getD false))
    x := x.push (!(h || (i ≥ u && x[i-u]?.getD false) || (i ≥ v && x[i-v]?.getD false)))
  return ⟨0,0,n,pack x 0 (n.log2+1)⟩

/-- The low bit is the oldest of the v history bits. -/
private def shortRun (u v ds s len : Nat) : Nat := Id.run do
  let mut tail := s
  let mut result := 0
  let mask := 1 ||| (1 <<< (v-u))
  for i in [:len] do
    let b := if ds.testBit i || tail &&& mask != 0 then 0 else 1
    tail := (tail >>> 1) + (b <<< (v-1))
    result := result ||| (b <<< i)
  return result

private def makeTable (u v : Nat) : Array Nat :=
  (Array.range (256 <<< v)).map fun k =>
    shortRun u v (k >>> v) (k &&& ((1 <<< v)-1)) 8

private def table14 := makeTable 1 4
private def table23 := makeTable 2 3

/-- Low eight output bits for a single transition block, recursively
concatenated without shifting a large integer by a few bits at a time. -/
private def emit (tbl : Array Nat) (v ds s n : Nat) : Nat → Nat
  | 0 => tbl[((ds &&& 255) <<< v) + s]! &&& ((1 <<< n)-1)
  | k+1 =>
    let w := 8 <<< k
    if n ≤ w then emit tbl v ds s n k
    else
      let x := emit tbl v (ds &&& ((1 <<< w)-1)) s w k
      let y := emit tbl v (ds >>> w) (x >>> (w-v)) (n-w) k
      x ||| (y <<< w)

private def play (v ds s n : Nat) : Nat :=
  let tbl := if v = 4 then table14 else table23
  s ||| (emit tbl v (ds >>> v) s (n-v) ((n-v).log2+1-3) <<< v)

/-- Reverse a six-letter transition on an arbitrary subset of the
possible histories. For sixteen histories split that subset into two
groups so the preimage table has just 2 * 64 * 256 entries. -/
private def makePreimages (u v : Nat) : Array Nat := Id.run do
  let mut ans := #[]
  for i in [:64] do
    let tx := (Array.range (1 <<< v)).map fun s =>
      (shortRun u v i s 6) >>> (6-v)
    for group in [:(1 <<< (v-3))] do
      let bits := (Array.range 8).map fun b => Id.run do
        let mut out := 0
        for s in [:tx.size] do
          if tx[s]! == group*8+b then out := out ||| (1 <<< s)
        return out
      for m in [:256] do
        let mut entry := 0
        for b in [:8] do
          if m.testBit b then entry := entry ||| bits[b]!
        ans := ans.push entry
  return ans

private def inverse14 := makePreimages 1 4
private def inverse23 := makePreimages 2 3

private structure Test where
  x : Nat
  y : Nat
  z : Nat
  t : Nat

private def init (v : Nat) : Test :=
  if v = 4 then ⟨43690,52428,61680,65280⟩ else ⟨170,204,240,0⟩

private def Test.done (p : Test) (v : Nat) : Bool :=
  let m := if v = 4 then 65535 else 255
  (p.x == 0 || p.x == m) && (p.y == 0 || p.y == m) &&
    (p.z == 0 || p.z == m) && (p.t == 0 || p.t == m)

private def Test.pull (p : Test) (v i : Nat) : Test :=
  if v = 4 then
    let f := fun m => inverse14[(i <<< 9)+(m &&& 255)]! |||
      inverse14[(i <<< 9)+256+(m >>> 8)]!
    ⟨f p.x,f p.y,f p.z,f p.t⟩
  else
    let f := fun m => inverse23[(i <<< 8)+m]!
    ⟨f p.x,f p.y,f p.z,0⟩

/-- Reverse scanning returns either the latest successful cut or the
preimages for the next, earlier block. -/
private def search (v ds n : Nat) (p : Test) : Nat → Nat ⊕ Test
  | 0 => Id.run do
    let mut q := p
    for i in [:n] do
      let j := n-1-i
      q := q.pull v ((ds >>> (6*j)) &&& 63)
      if q.done v then return .inl (6*j)
    return .inr q
  | k+1 =>
    let w := 32 <<< k
    if n ≤ w then search v ds n p k
    else
      match search v (ds >>> (6*w)) (n-w) p k with
      | .inl i => .inl (6*w+i)
      | .inr q => search v (ds &&& ((1 <<< (6*w))-1)) w q k

private def inverse (u v g m : Nat) : Nat := Id.run do
  let mut a := 0
  for s in [:(1 <<< v)] do
    let t := (s >>> 1) + (shortRun u v g s 1 <<< (v-1))
    if m.testBit t then a := a ||| (1 <<< s)
  return a

private def latest (u v ds span : Nat) : Option Nat := Id.run do
  let n := (span-v)/6
  let mut q := init v
  for i in [:(span-v)%6] do
    let f := inverse u v ((ds >>> (span-1-i)) &&& 1)
    q := ⟨f q.x,f q.y,f q.z,f q.t⟩
  if q.done v then return some (6*n)
  match search v (ds >>> v) n q (n.log2+1-5) with
  | .inl j => return some j
  | .inr _ => return none

private def reset (v ds span : Nat) : Nat := Id.run do
  let mut p := init v
  for i in [v:span] do
    if v = 4 then
      let w := if ds.testBit i then 0 else 65535 - (p.x ||| p.t)
      p := ⟨p.y,p.z,p.t,w⟩
    else
      let w := if ds.testBit i then 0 else 255 - (p.x ||| p.y)
      p := ⟨p.y,p.z,w,0⟩
    if p.done v then return i+1-v
  return span

private def obtainCell (u v : Nat) (base : Cell) : Nat → Nat → Nat → StateM Cache Cell
  | 0, _, _ => pure base
  | fuel+1, t, left => do
    if t < base.size then return base
    let old := (← getThe Cache).get? t
    if let some c := old then
      if c.start+c.skip ≤ left then return c
    let span := max 288 ((old.map fun c => min 4096 c.size).getD 0)
    for i in [:left.log2+2] do
      let lo := (left - (span <<< i))/6*6
      if lo = 0 then break
      let p ← obtainCell u v base fuel (t/2) (lo/2)
      let q ← obtainCell u v base fuel (t/3) (lo/3)
      let ds := signals lo (left-lo) p.out q.out
      let r := reset v ds (left-lo)
      if r+v ≤ left-lo then
        let n := t+1-lo
        let c : Cell := ⟨lo,r,n,play v (signals lo n p.out q.out) 0 n⟩
        modify fun h => h.insert t c
        return c
    let c := origin u v (t+1)
    modify fun h => h.insert t c
    return c

/-- A request stores a heap endpoint and the left edge of the
required interval, both before taking quotients. -/
private def graph (u v : Nat) (requests : Array (Nat × Nat)) : Array (Nat × Cell) := Id.run do
  let base := origin u v cutoff
  let ask : StateM Cache Unit := do
    for (t,a) in requests do
      let _ ← obtainCell u v base (t.log2+1) t a
  let cache := (ask.run {}).2
  let mut wanted : Std.HashMap Nat Nat := {}
  for (t,a) in requests do
    wanted := wanted.insert t (min a (wanted.getD t a))
  let mut nodes := #[]
  for (t,c) in cache.toArray.qsort (fun l r => l.1 > r.1) do
    if let some left := wanted.get? t then
      if c.start = 0 then
        nodes := nodes.push (t,c)
      else
        let p := cache.getD (t/2) base
        let q := cache.getD (t/3) base
        let ds := signals c.start (left-c.start) p.out q.out
        let j := (latest u v ds (left-c.start)).getD 0
        let a := c.start+j
        let r := reset v (ds >>> j) (left-a)
        nodes := nodes.push (t,⟨a,r,c.size-j,c.bits >>> j⟩)
        for d in [2,3] do
          wanted := wanted.insert (t/d) (min (a/d) (wanted.getD (t/d) (a/d)))
  return nodes.push (cutoff-1,base)

private theorem initial (u v n x : Nat)
    (h : (decide (0 < u ∧ u < v) && baseOK u v n x) = true) :
    Known u v ⟨0,n,x⟩ := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact base_sound h.1.1 h.1.2 h.2

private theorem derive (u v : Nat) (l : Line) (p q : Window)
    (hp : Known u v p) (hq : Known u v q)
    (h : (decide (0 < u ∧ u < v) && l.check u v p q) = true) : Known u v l.out := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact l.sound h.1.1 h.1.2 hp hq h.2

open Lean

/-- Keep long bit strings in a balanced tree of exportable numerals. -/
private def tree (x : Nat) : Nat → Expr
  | 0 => mkRawNatLit x
  | k+1 =>
    if x = 0 then mkRawNatLit 0 else
    let w := 4096 <<< k
    mkApp2 (mkConst ``Nat.lor) (tree (x &&& ((1 <<< w)-1)) k)
      (mkApp2 (mkConst ``Nat.shiftLeft) (tree (x >>> w) k) (mkRawNatLit w))

private def literal (x : Nat) : Expr := tree x ((x.log2+1).log2+1-12)

private def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

/-- A window, the expression representing it and its kernel-checked proof. -/
private structure Record where
  data : Window
  win : Expr
  proof : Expr
  deriving Inhabited

private def record (u v : Nat) (w : Window) (e h : Expr) : MetaM Record := do
  let ty := mkApp3 (mkConst ``Known) (mkRawNatLit u) (mkRawNatLit v) e
  let name ← Meta.mkAuxLemma [] ty h (kind? := some `quotient) (cache := false)
  return ⟨w,e,mkConst name⟩

private def baseRecord (u v : Nat) (c : Cell) : MetaM Record := do
  let n := mkRawNatLit c.size
  let x := literal c.bits
  let e := mkApp3 (mkConst ``Window.mk) (mkRawNatLit 0) n x
  record u v c.out e (mkApp5 (mkConst ``initial) (mkRawNatLit u) (mkRawNatLit v) n x yes)

private def shortRows (v ds r : Nat) : MetaM Expr :=
  Meta.mkListLit (mkConst ``Nat) ((List.range (1 <<< v)).map fun i =>
    literal (play v ds i (r+v)))

private def build (u v : Nat) (c : Cell) (p q : Record) : MetaM Record := do
  if c.start = 0 then return ← baseRecord u v c
  let ds := signals c.start (c.skip+v) p.data q.data
  let rows ← shortRows v ds c.skip
  let l := mkApp7 (mkConst ``Line.mk) (mkRawNatLit c.start) (mkRawNatLit c.size)
    (mkRawNatLit c.skip) (literal c.bits) rows (mkRawNatLit 0) (mkRawNatLit 0)
  record u v c.out (mkApp (mkConst ``Line.out) l)
    (mkAppN (mkConst ``derive) #[mkRawNatLit u,mkRawNatLit v,l,p.win,q.win,p.proof,q.proof,yes])

private def checkedRows (u v : Nat) (requests : Array (Nat × Nat)) :
    MetaM (Nat → Record) := do
  let nodes := graph u v requests
  let mut records : Std.HashMap Nat Record := {}
  let base ← baseRecord u v nodes.back!.2
  for i in [:nodes.size-1] do
    let (t,c) := nodes[nodes.size-2-i]!
    let p := records.getD (t/2) base
    let q := records.getD (t/3) base
    let h ← build u v c p q
    records := records.insert t h
  return fun m => records.getD m base

/-- One slot of width 2·10^13. Only the first half can supply a sample. -/
def Slot (u i x : Nat) :=
  50000000000000000+20000000000000*i ≤ x ∧
  x ≤ 50010000000000000+20000000000000*i ∧
  x%5 ≠ u ∧ x%5 ≠ 5-u ∧ value u (5-u) x = 0

def Block (u i k : Nat) := ∀ j, i ≤ j → j < i+k → ∃ x, Slot u j x

theorem join {u i a b : Nat} (h : Block u i a) (g : Block u (i+a) b) :
    Block u i (a+b) := by
  intro j lo hi
  by_cases e : j < i+a
  · exact h j lo e
  exact g j (by omega) (by omega)

private theorem baseBlock (u i : Nat) : Block u i 0 := by
  intro j lo hi
  omega

private theorem prepend (u v i n x : Nat) (w : Window) (hw : Known u v w)
    (h : (decide (v=5-u ∧ 50000000000000000+20000000000000*i ≤ x ∧
      x ≤ 50010000000000000+20000000000000*i ∧ x%5≠u ∧ x%5≠5-u ∧
      w.start ≤ x ∧ x < w.start+w.size) && w.bits.testBit (x-w.start)) = true)
    (rest : Block u (i+1) n) : Block u i (n+1) := by
  intro j lo hi
  by_cases eq : j=i
  · subst j
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨rfl,b,c,d,e,f,g⟩,bit⟩ := h
    have z := (hw (x-w.start) (by omega)).mp bit
    rw [Nat.add_sub_of_le f] at z
    exact ⟨x,b,c,d,e,z⟩
  exact rest j (by omega) (by omega)

open Lean.Elab.Term in
elab "packedHits% " u:num i:num "[" xs:num,* "]" : term => do
  let u := u.getNat
  let i := i.getNat
  let v := 5-u
  let input := xs.getElems.map fun x => x.getNat
  let rows ← checkedRows u v (input.map fun t => (t,t))
  let mut out := mkApp2 (mkConst ``baseBlock) (mkRawNatLit u) (mkRawNatLit (i+input.size))
  for n in [:input.size] do
    let j := input.size-1-n
    let t := input[j]!
    let w := rows t
    let args := #[u,v,i+j,n,t].map mkRawNatLit
    out := mkAppN (mkConst ``prepend) (args ++ #[w.win,w.proof,yes,out])
  return out

end IMark.Long.Sparse.RayHundred
