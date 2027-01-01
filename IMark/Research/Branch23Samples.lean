import IMark.Research.SparseAlignedRays

/-!
# A complete interval of 130870 samples

The earlier sparse calculation supplies a candidate trace. This module
rechecks the recurrence on that trace and the entire arithmetic
progression of requested bits in one kernel computation.
-/

namespace IMark.Long.Branch23

open Sparse Bits

private def line (w : Nat) := striped 30 17 1 (2^w-1)

private def mask := line 130870

private theorem spread_one {w i : Nat} (hi : i < w) (hw : w ≤ 2^17) :
    (line w).testBit (30*i) = true := by
  rw [line,striped_eq_spread (by decide),spread_spec (by decide),
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  refine ⟨Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le hi hw) (by decide),
    Nat.dvd_mul_right _ _,?_⟩
  rwa [Nat.mul_div_cancel_left _ (by decide)]

private theorem member {i : Nat} (hi : i < 130870) : mask.testBit (30*i) = true :=
  spread_one hi (by decide)

private def check (a n : Nat) (p q : Window) (y : Nat) : Bool :=
  let b := a-a%6
  let w := n+3+a%6
  covers b w 2 p && covers b w 3 q &&
    runOK 2 3 (n+3) (signals b w p q >>> (a%6)) y &&
    !y.testBit 2 && ((y >>> 10) &&& mask == mask) && decide (3926080 < n+3)

private theorem recover (a n k : Nat) (p q : Window) (y : Nat)
    (hp : Known 2 3 p) (hq : Known 2 3 q) (ok : check a n p q y = true)
    (h : Flip23 a n k) : ∀ i, i < 130870 → value 2 3 (a+(10+30*i)) = 0 := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨h₂,h₃⟩,run⟩,start⟩,hits⟩,high⟩ := ok
  have := h.valid
  have inputs := incoming (by omega) (by omega) hp hq h₂ h₃
  have hd : Gates 2 3 a (n+3) (signals (a-a%6) (n+3+a%6) p q >>> (a%6)) := by
    intro j hj
    rw [Nat.testBit_shiftRight,inputs _ (by omega),show a-a%6+(a%6+j) = a+j by omega]
  have hf := (trial_legal (by decide : 0 < 2) (by decide : 2 < 3)
    (show 3 ≤ a by omega) y).1
  have ht := real_follows (by decide : 0 < 2) (by decide : 2 < 3) a
  have seed : trial 2 3 a y (a+2) ≠ 0 := by
    rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left,start]
    decide
  have trueSeed := (h.inverse _ ht).mp h.truth
  intro i hi
  have hit := congrArg (fun b : Nat => b.testBit (30*i)) hits
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,member hi,Bool.and_true] at hit
  apply (h.split _ _ hf ht (iff_of_false seed trueSeed) _ (by change a+10 ≤ a+(10+30*i); omega)).mp
  apply (run_sound (r := 0) (by decide) (by decide) hd run hf _ (by omega) (Nat.zero_le _)).mp hit
  intro j hj
  rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  split <;> simp_all

namespace Replay

open Lean

open Lean.Elab.Term in
elab "branchTrace% " k:num : term => do
  let yes := mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  for (_,info) in (← getEnv).constants.toList do
    let ty := info.type
    unless ty.isAppOfArity ``Flip 5 && ty.appArg!.rawNatLit? == some k.getNat do continue
    let some body := info.value? (allowOpaque := true) | continue
    let l := body.getAppArgs
    unless l.size == 11 && l[7]!.isAppOfArity ``Observation.mk 3 do continue
    let y := l[7]!.getAppArgs[1]!
    return mkAppN (mkConst ``recover) #[l[2]!,l[3]!,l[4]!,l[5]!,l[6]!,y,l[8]!,l[9]!,yes]
  throwError "no candidate trace for code {k.getNat}"

end Replay

def pivot := 2^62 * 3^92
def first := pivot-76699

set_option Elab.async false in
set_option maxHeartbeats 50000000 in
private theorem allBits : ∀ i, i < 130870 → value 2 3 (tripleStart+(10+30*i)) = 0 :=
  (branchTrace% 515) triple23

theorem samples (q : Nat) (lo : first ≤ q) (hi : q < first+130870) :
    value 2 3 (30*q-1) = 0 := by
  have e : 30*first = tripleStart+11 := by decide +kernel
  rw [show 30*q-1 = tripleStart+(10+30*(q-first)) by omega]
  exact allBits _ (by omega)

end IMark.Long.Branch23
