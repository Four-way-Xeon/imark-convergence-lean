import IMark.Research.SparseProfile
import Lean.Elab.Term

/-!
# Generating a sparse candidate

The untrusted search works backwards. For a fixed endpoint it extends
the requested interval to the left until it finds a short synchronizing
prefix, then asks for the corresponding quotient intervals. If no such
prefix is found the search can always fall back to the origin. Every
accepted bit must still pass the independent checker in Sparse.lean.
-/

namespace IMark.Long.Sparse

private structure Data where
  start : Nat
  skip : Nat
  bits : Array Bool
  rows : List Nat
  deriving Inhabited

private abbrev Cache := Std.HashMap Nat Data

private def origin (u v n : Nat) : Data := Id.run do
  let mut x := Array.emptyWithCapacity n
  for i in [:n] do
    let h := i > 0 && ((i%2 == 0 && x[i/2]?.getD false) || (i%3 == 0 && x[i/3]?.getD false))
    x := x.push (!(h || (i ≥ u && x[i-u]?.getD false) || (i ≥ v && x[i-v]?.getD false)))
  return ⟨0,0,x,[]⟩

private def gate (p q : Data) (m : Nat) : Bool :=
  (m%2 == 0 && p.bits[m/2-p.start]?.getD false) ||
  (m%3 == 0 && q.bits[m/3-q.start]?.getD false)

/-- Compute a chronological Boolean word with prescribed first v bits. -/
private def play (u v a n s : Nat) (p q : Data) : Array Bool := Id.run do
  let mut x := Array.emptyWithCapacity n
  for j in [:n] do
    let z := if j < v then s.testBit j
      else !(gate p q (a+j) || x[j-u]?.getD false || x[j-v]?.getD false)
    x := x.push z
  return x

private def pack (x : Array Bool) (i : Nat) : Nat → Nat
  | 0 => if x[i]?.getD false then 1 else 0
  | k+1 =>
    if i ≥ x.size then 0
    else
      let w := 2^k
      pack x i k ||| (pack x (i+w) k <<< w)

/-- Search from b-1 down to lo by composing the v-bit state maps on
the right. A constant composite forgets every possible earlier history. -/
private def syncStart (u v lo b : Nat) (p q : Data) : Option Nat := Id.run do
  let size := 2^v
  let mut tail := (List.range size).toArray
  for j in [:b-lo] do
    let m := b-1-j
    let h := gate p q m
    let mut prev := Array.emptyWithCapacity size
    for s in [:size] do
      let z := !(h || s.testBit (u-1) || s.testBit (v-1))
      let t := (2*s)%size + z.toNat
      prev := prev.push (tail[t]?.getD 0)
    tail := prev
    if m ≥ lo+v && (m-v)%6 == 0 && tail.all (· == tail[0]?.getD 0) then
      return some (m-v)
  return none

/-- Each mask encodes a set of v-bit histories. Table lookup sends a
whole set through one transition of the Boolean recurrence. -/
private def transitions (u v : Nat) (h : Bool) : Array Nat := Id.run do
  let size := 2^v
  let mut out := #[0]
  for mask in [1:2^size] do
    let s := mask.log2
    let bit := !(h || s.testBit (u-1) || s.testBit (v-1))
    let t := (2*s)%size + bit.toNat
    let rest := mask-(1 <<< s)
    out := out.push (out[rest]?.getD 0 ||| (1 <<< t))
  return out

private structure Machine where
  openStep : Array Nat
  shutStep : Array Nat

private def resetTime (v : Nat) (mach : Machine) (a b : Nat) (p q : Data) : Option Nat := Id.run do
  let mut mask := 2^(2^v)-1
  for i in [a+v:b] do
    let step := if gate p q i then mach.shutStep else mach.openStep
    mask := step[mask]?.getD 0
    if mask &&& (mask-1) == 0 then return some (i+1-a-v)
  return none

private def makeData (u v a r n : Nat) (p q : Data) : Data :=
  let w := r+v
  let rows := (List.range (2^v)).map fun s =>
    pack (play u v a w s p q) 0 (w.log2+1)
  ⟨a,r,play u v a n 0 p q,rows⟩

/-- Cached suffixes may grow when a second path needs a longer word.
Integer division by two or three strictly decreases the endpoint, so
the logarithmic fuel suffices. The checker also detects insufficient data. -/
private def obtainData (u v : Nat) (base : Data) (mach : Machine) :
    Nat → Nat → Nat → StateM Cache Data
  | 0, _, _ => pure base
  | fuel+1, t, left => do
    if t < base.bits.size then return base
    let cache ← getThe Cache
    if let some old := cache.get? t then
      if old.start+old.skip ≤ left then return old
    let earlier := (cache.get? t).map (fun old => min 4096 old.bits.size) |>.getD 0
    let span := max 192 earlier
    for j in [:left.log2+2] do
      let lo := (left - (span <<< j)) / 6 * 6
      if lo = 0 then break
      let p ← obtainData u v base mach fuel (t/2) (lo/2)
      let q ← obtainData u v base mach fuel (t/3) (lo/3)
      if let some r := resetTime v mach lo left p q then
        let z : Data := ⟨lo,r,play u v lo (t+1-lo) 0 p q,[]⟩
        modify fun c => c.insert t z
        return z
    let z := origin u v (t+1)
    modify fun c => c.insert t z
    return z

private def cutoff : Nat := 49152

/-- First discover the true bits. Then visit endpoints in decreasing
order, combining simultaneous requests for the same quotient and
selecting a short prefix for each retained window. -/
private def graph (u v a n : Nat) : Array (Nat × Data) := Id.run do
  let t := a+n-1
  let b := a-a%6
  let base := origin u v cutoff
  let mach := Machine.mk (transitions u v false) (transitions u v true)
  let request : StateM Cache Unit := do
    let _ ← obtainData u v base mach (t.log2+1) (t/2) (b/2)
    let _ ← obtainData u v base mach (t.log2+1) (t/3) (b/3)
  let cache := (request.run {}).2
  let mut wanted : Std.HashMap Nat Nat := {}
  wanted := (wanted.insert (t/2) (b/2)).insert (t/3) (b/3)
  let mut out := #[]
  for (m,old) in cache.toArray.qsort (fun l r => l.1 > r.1) do
    if let some left := wanted.get? m then
      if old.start = 0 then
        out := out.push (m,old)
      else
        let p := cache.getD (m/2) base
        let q := cache.getD (m/3) base
        let a' := (syncStart u v old.start left p q).getD old.start
        let r := (resetTime v mach a' left p q).getD old.skip
        out := out.push (m,makeData u v a' r (m+1-a') p q)
        for d in [2,3] do
          wanted := wanted.insert (m/d) (min (a'/d) (wanted.getD (m/d) (a'/d)))
  return out.push (cutoff-1,base)

/-- Left-to-right certificate statistics. The final item is the largest
number of bits inspected in any reset certificate row. -/
def stats (u v a n : Nat) : Nat × Nat × Nat := Id.run do
  let nodes := graph u v a n
  let mut count := 0
  let mut longest := 0
  for (_,p) in nodes do
    count := count + p.bits.size
    longest := max longest (p.skip+v)
  return (nodes.size,count,longest)

/-- Keep each numeral small so that proof export remains practical. -/
private def tree (x : Array Bool) (i : Nat) : Nat → Lean.Expr
  | 0 => Lean.mkRawNatLit (pack x i 12)
  | k+1 =>
    if i ≥ x.size then Lean.mkRawNatLit 0
    else
      let w := 4096 * 2^k
      Lean.mkApp2 (Lean.mkConst ``Nat.lor) (tree x i k)
        (Lean.mkApp2 (Lean.mkConst ``Nat.shiftLeft) (tree x (i+w) k) (Lean.mkRawNatLit w))

private def literal (x : Array Bool) : Lean.Expr :=
  tree x 0 (x.size.log2+1-12)

open Lean in
private def makeBook (nodes : Array (Nat × Data)) : MetaM Expr := do
  let mut lines := #[]
  for i in [:nodes.size] do
    let (m,l) := nodes[i]!
    let offset := fun d =>
      let j := (nodes.findIdx? (fun x => x.1 == m/d)).getD (nodes.size-1)
      mkRawNatLit (j-i-1)
    let rows ← Meta.mkListLit (mkConst ``Nat) (l.rows.map mkRawNatLit)
    lines := lines.push (mkApp7 (mkConst ``Line.mk) (mkRawNatLit l.start)
      (mkRawNatLit l.bits.size) (mkRawNatLit l.skip) (literal l.bits) rows (offset 2) (offset 3))
  Meta.mkListLit (mkConst ``Line) lines.toList

open Lean Elab Term in
elab "sparse% " u:num v:num " from " a:num " length " n:num " seeds " s:num "," t:num : term => do
  if !((u.getNat,v.getNat) == (1,4) || (u.getNat,v.getNat) == (2,3)) then
    throwError "candidate generation supports the two starred subtraction pairs"
  if a.getNat < 3 * cutoff then
    throwError "for small examples use a direct prefix certificate"
  let nodes := graph u.getNat v.getNat a.getNat n.getNat
  let book ← makeBook nodes
  let trace := fun i => literal (play u.getNat v.getNat a.getNat n.getNat i nodes[0]!.2 nodes[1]!.2)
  let pair ← Meta.mkAppM ``Prod.mk #[trace s.getNat, trace t.getNat]
  Meta.mkAppM ``Prod.mk #[book,pair]

theorem certified {u v a n : Nat} (data : List Line × Nat × Nat)
    (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (hal : 6 ≤ a) (hn : 0 < n)
    (h : witness u v a n data.1 data.2.1 data.2.2 = true) :
    ∀ c, PaperBound u v c → n ≤ c :=
  lower hu hv ha hal hn h

open Lean Elab Term in
elab "profile% " u:num v:num " from " a:num " length " n:num " split " r:num : term => do
  let u := u.getNat
  let v := v.getNat
  let a := a.getNat
  let n := n.getNat
  let r := r.getNat
  if !((u,v) == (1,4) || (u,v) == (2,3)) then
    throwError "candidate generation supports the two starred subtraction pairs"
  if a < 3 * cutoff then
    throwError "for small examples use a direct prefix certificate"
  let nodes := graph u v a (n+v)
  let p := nodes[0]!.2
  let q := nodes[1]!.2
  let data := makeData u v a r (n+v) p q
  let book ← makeBook nodes
  let x := literal (play u v a (n+v) (1 <<< (v-1)) p q)
  let y := literal data.bits
  let rows ← Meta.mkListLit (mkConst ``Nat) (data.rows.map mkRawNatLit)
  let rest ← Meta.mkAppM ``Prod.mk #[y,rows]
  let pair ← Meta.mkAppM ``Prod.mk #[x,rest]
  Meta.mkAppM ``Prod.mk #[book,pair]

theorem certifyProfile {u v a n r : Nat} (data : List Line × Nat × Nat × List Nat)
    (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (hal : 6 ≤ a)
    (h : verify u v a n r data.1 data.2.1 data.2.2.1 data.2.2.2 = true) :
    Profile u v a n :=
  verified hu hv ha hal h

end IMark.Long.Sparse
