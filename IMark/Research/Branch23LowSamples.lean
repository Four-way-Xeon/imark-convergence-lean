import IMark.Research.Branch23Low
import IMark.Research.Branch23Samples

/-!
# Exact reading of the 392610 positions 10m-1

The sparse trace is independently checked against the same recurrence.
Equality of bit masks checks both the positive samples and all four
exceptions. The exceptions below are zero-based sample indices.
-/

namespace IMark.Long.Branch23.Low

open Sparse Bits

def Good (i : Nat) := i ≠ 41140 ∧ i ≠ 41141 ∧ i ≠ 100189 ∧ i ≠ 159238

private def line (w : Nat) := 2^w-1

private def flags (a b c d : Nat) : Nat :=
  (2^a) ||| (2^b) ||| (2^c) ||| (2^d)

private def holes := flags 41140 41141 100189 159238

private theorem flag_bits (i a b c d : Nat) :
    (flags a b c d).testBit i = false ↔ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  simp [flags,Nat.testBit_two_pow,and_assoc]
  omega

private def mask := striped 10 19 1 (line 392610)

private def selected := striped 10 19 1 (line 392610 ^^^ holes)

private theorem at_bit {i x : Nat} (hi : i < 392610) :
    (striped 10 19 1 x).testBit (10*i) = true ↔ x.testBit i = true := by
  rw [striped_eq_spread (by decide),spread_spec (by decide),
    Nat.mul_div_cancel_left _ (by decide),and_iff_right (Nat.dvd_mul_right _ _),
    and_iff_right (by omega)]

private theorem on_line {i w : Nat} (hi : i < w) : (line w).testBit i = true := by
  rw [line,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact hi

private theorem points {i y : Nat} (hi : i < 392610)
    (eq : y >>> 10 &&& mask = selected) : y.testBit (10+10*i) = true ↔ Good i := by
  have e := congrArg (fun x : Nat => x.testBit (10*i)) eq
  have m : mask.testBit (10*i) = true := (at_bit (x := line 392610) hi).mpr (on_line hi)
  have e' : y.testBit (10+10*i) = selected.testBit (10*i) := by
    simpa only [Nat.testBit_and,Nat.testBit_shiftRight,m,Bool.and_true] using e
  rw [e',selected,at_bit hi,Nat.testBit_xor,on_line hi]
  have f : holes.testBit i = false ↔ Good i := flag_bits _ _ _ _ _
  simpa only [Bool.true_xor,Bool.not_eq_true'] using f

private def check (a n : Nat) (p q : Window) (y : Nat) : Bool :=
  let b := a-a%6
  let w := n+3+a%6
  covers b w 2 p && covers b w 3 q &&
    runOK 2 3 (n+3) (signals b w p q >>> (a%6)) y &&
    !y.testBit 2 && ((y >>> 10) &&& mask == selected) && decide (3926100 < n+3)

private theorem recover (a n k : Nat) (p q : Window) (y : Nat)
    (hp : Known 2 3 p) (hq : Known 2 3 q) (ok : check a n p q y = true)
    (h : Flip23 a n k) : ∀ i, i < 392610 →
      (value 2 3 (a+(10+10*i)) = 0 ↔ Good i) := by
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
  have w := h.split _ _ hf ht (iff_of_false seed trueSeed) (a+(10+10*i))
    (by change a+10 ≤ a+(10+10*i); omega)
  rw [← w,← run_sound (r := 0) (by decide) (by decide) hd run hf _ (by omega) (Nat.zero_le _)]
  · exact points hi hits
  intro j hj
  rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  split <;> simp_all

namespace Replay

open Lean

open Lean.Elab.Term in
elab "lowTrace% " k:num : term => do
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

set_option Elab.async false in
set_option maxHeartbeats 50000000 in
private theorem allBits : ∀ i, i < 392610 →
    (value 2 3 (tripleStart+(10+10*i)) = 0 ↔ Good i) :=
  (lowTrace% 515) triple23

theorem samples (i : Nat) (hi : i < 392610) : Sample (3*first+i) ↔ Good i := by
  have e : 30*first = tripleStart+11 := by decide +kernel
  unfold Sample
  rw [show 10*(3*first+i)-1 = tripleStart+(10+10*i) by omega]
  exact allBits _ hi

end IMark.Long.Branch23.Low
