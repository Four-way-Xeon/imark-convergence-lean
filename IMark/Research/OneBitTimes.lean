import IMark.Research.OneBitRays
import IMark.Research.OneBitRecord

/-!
# Three exact first-pass times at each of three blocks of starts

An earlier late disagreement rules out the bulk of the delays.
The remaining checks use two 100-bit prefixes and one suffix of
at most 86 bits per block. Each prefix is aligned to the first
of the sixty restarts, not to the original prediction.
-/

namespace IMark.Long.OneBit.Batch

open Rank Sparse

variable {u v b threshold x y w : Nat} {r : Record}

def Record.box (r : Record) (u v : Nat) : Box :=
  ⟨build u v r.input true,build u v r.input false,r.truth⟩

def ready (r : Record) (u v t x y w : Nat) :=
  let a := r.box u v
  valid u v r.input true a.zero && valid u v r.input false a.one &&
  decide (36 ≤ t ∧ t ≤ x ∧ t ≤ y ∧ t ≤ w) &&
  scans a r.later .truth (x-t) && scans a r.later .ones (y-t) &&
  scans a r.later .next (w-t)

def Times (u v b x y w : Nat) :=
  First u v b x .truth ∧ First u v b y .ones ∧ First u v b w .next

theorem Record.times (g : Star u v) (h : r.Correct u v b threshold)
    (short : Refutes u v b (threshold-1)) (ok : ready r u v threshold x y w = true) :
    Times u v b x y w := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨l₀,l₁⟩,ht,hx,hy,hw⟩,a⟩,d⟩,e⟩ := ok
  have front : (r.box u v).Valid u v b := ⟨h.2.1,r.input,h.1,l₀,l₁⟩
  have early (z : Kind) (i : Nat) (lo : 36 ≤ i) (hi : i < threshold) :=
    short i lo (by omega) z
  exact ⟨first g front h.2.2 ht (early _) hx a,
    first g front h.2.2 ht (early _) hy d,
    first g front h.2.2 ht (early _) hw e⟩

namespace Read

open Lean

private def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

/- Select previously generated data by prefix code. The kernel
rechecks both prefixes and the suffix against both true quotient
windows. No fact depends on the order of the declaration search. -/
open Lean.Elab.Term in
elab "shortView% " k:num offset:num threshold:num r:ident : term => do
  let record ← elabTerm r (some (mkConst ``Record))
  for (_,info) in (← getEnv).constants.toList do
    let ty := info.type
    unless ty.isAppOfArity ``Flip 5 && ty.appArg!.rawNatLit? == some k.getNat do continue
    let some body := info.value? (allowOpaque := true) | continue
    let l := body.getAppArgs
    unless l.size == 11 && l[7]!.isAppOfArity ``Observation.mk 3 do continue
    let o := l[7]!.getAppArgs
    return mkAppN (mkConst ``Record.sound)
      #[l[0]!,l[1]!,l[2]!,l[3]!,l[4]!,mkRawNatLit offset.getNat,
        mkRawNatLit threshold.getNat,l[5]!,l[6]!,o[0]!,o[1]!,record,l[8]!,l[9]!,yes]
  throwError "no certified observation with prefix code {k.getNat}"

end Read

def data14 : Record :=
  ⟨0x510c60104461804510c601140,0xa5294a5290a5290a5294a4a5,0x2318cf39aeef3ce6b98cf7⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem record14 : data14.Correct 1 4 (rayStart14+12) 3694248 := by
  exact (shortView% 73 12 3694248 data14) (by decide) ray14

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem times14 : Times 1 4 (rayStart14+12) 3694316 3694333 3694326 :=
  Record.times ray14.game record14 refutes14 (by decide +kernel)

def data23 : Record :=
  ⟨0x4240148501405214058148501,0x318c6318c6318c631846318c6,0x9eaf6ade97bdab7b7⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem record23 : data23.Correct 2 3 (rayStart+14) 3149424 := by
  exact (shortView% 1601 14 3149424 data23) (by decide) ray23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem times23 : Times 2 3 (rayStart+14) 3149487 3149492 3149489 :=
  Record.times ray23.game record23 refutes23 (by decide +kernel)

def dataTriple : Record :=
  ⟨0x840940521034014840d015240,0x18c6318c6188c631862188c31,0xf7ab6af6b7ade94b7ab6⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 60000000 in
theorem recordTriple : dataTriple.Correct 2 3 (tripleStart+5) 3926016 := by
  exact (shortView% 515 5 3926016 dataTriple) (by decide) triple23

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
theorem timesTriple : Times 2 3 (tripleStart+5) 3926096 3926095 3926094 :=
  Record.times triple23.game recordTriple triple_refutes23 (by decide +kernel)

end IMark.Long.OneBit.Batch
