import IMark.Research.SparseRange23
import IMark.Research.SparseAligned

/-!
# Exact delays at two highly divisible starts

Let T = 5·2^63·3^92. Both immediate quotients of T are zeros, so its
projection weight is one. At 3T the weight is zero. Yet the two local
waiting times for full numerical agreement exceed 945,000 and 1,625,000.
These examples do not assume any global bound.
-/

namespace IMark.Long.Sparse

open OffsetGrid

private def traceOK (a n i : Nat) (p q : Window) (y : Nat) : Bool :=
  let b := a-a%6
  let w := n+3+a%6
  covers b w 2 p && covers b w 3 q &&
    runOK 2 3 (n+3) (signals b w p q >>> (a%6)) y &&
    !y.testBit 2 && y.testBit i && decide (10 ≤ i ∧ i < n+3)

/-- The input word only needs a nonzero last seed. Check the whole
recurrence again, then transfer the queried bit to actual play. -/
private theorem traceZero (a n k i : Nat) (p q : Window) (y : Nat)
    (hp : Known 2 3 p) (hq : Known 2 3 q) (ok : traceOK a n i p q y = true)
    (h : Flip23 a n k) : value 2 3 (a+i) = 0 := by
  simp only [traceOK,Bool.and_eq_true, Bool.not_eq_true',decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨h₂,h₃⟩,run⟩,start⟩,hit⟩,lo,hi⟩ := ok
  have := h.valid
  have inputs := incoming (by omega) (by omega) hp hq h₂ h₃
  have hd : Gates 2 3 a (n+3)
      (signals (a-a%6) (n+3+a%6) p q >>> (a%6)) := by
    intro j hj
    rw [Nat.testBit_shiftRight,inputs _ (by omega),show a-a%6+(a%6+j) = a+j by omega]
  have hf := (trial_legal (by decide : 0 < 2) (by decide : 2 < 3)
    (show 3 ≤ a by omega) y).1
  have ht := real_follows (by decide : 0 < 2) (by decide : 2 < 3) a
  have seed : trial 2 3 a y (a+2) ≠ 0 := by
    rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left,start]
    decide
  have trueSeed := (h.inverse _ ht).mp h.truth
  apply (h.split _ _ hf ht (iff_of_false seed trueSeed) _ (by change a+10 ≤ a+i; omega)).mp
  apply (run_sound (r := 0) (by decide) (by decide) hd run hf _ hi (Nat.zero_le _)).mp hit
  intro j hj
  rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  split <;> simp_all

namespace Sample

open Lean

private def yes : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

/- Reuse a checked quotient window. The selected bit, containment,
and game parameters must all check in the kernel. -/
open Lean.Elab.Term in
elab "sampleZero% " x:num : term => do
  let t := x.getNat
  for (name,info) in (← getEnv).constants.toList do
    let ty := info.type
    unless ty.isAppOfArity ``Known 3 do continue
    unless ty.getAppArgs[0]!.rawNatLit? == some 2 &&
      ty.getAppArgs[1]!.rawNatLit? == some 3 do continue
    let w := ty.appArg!
    unless w.isAppOfArity ``Line.out 1 do continue
    let l := w.appArg!.getAppArgs
    unless l.size == 7 do continue
    let some a := l[0]!.rawNatLit? | continue
    let some n := l[1]!.rawNatLit? | continue
    let some r := l[2]!.rawNatLit? | continue
    unless a+r ≤ t && t < a+n do continue
    return mkAppN (mkConst ``Facts.read)
      #[mkRawNatLit 2,mkRawNatLit 3,mkRawNatLit t,mkConst ``Bool.true,w,mkConst name,yes]
  throwError "no checked quotient at {t}"

/- The earlier proof supplies candidate data only. Neither generated
names nor the old Boolean check are used in the new verification. -/
open Lean.Elab.Term in
elab "sampleTrace% " k:num i:num : term => do
  for (_,info) in (← getEnv).constants.toList do
    let ty := info.type
    unless ty.isAppOfArity ``Flip 5 && ty.appArg!.rawNatLit? == some k.getNat do continue
    let some body := info.value? (allowOpaque := true) | continue
    let l := body.getAppArgs
    unless l.size == 11 && l[7]!.isAppOfArity ``Observation.mk 3 do continue
    let y := l[7]!.getAppArgs[1]!
    return mkAppN (mkConst ``traceZero)
      #[l[2]!,l[3]!,l[4]!,mkRawNatLit i.getNat,l[5]!,l[6]!,y,l[8]!,l[9]!,yes]
  throwError "no candidate trace for code {k.getNat}"

end Sample

set_option Elab.async false in
set_option maxHeartbeats 50000000 in
theorem ray_quotients23 :
    value 2 3 (rayCenter/2) = 0 ∧ value 2 3 (rayCenter/3) = 0 := by
  exact ⟨sampleZero% 1811278240033217420143871443999788530888336553377995147255480320,sampleZero% 1207518826688811613429247629333192353925557702251996764836986880⟩

set_option Elab.async false in
set_option maxHeartbeats 50000000 in
theorem triple_center_zero23 : value 2 3 (3*rayCenter) = 0 := by
  rw [show 3*rayCenter = tripleStart+2300981 by decide +kernel]
  exact (sampleTrace% 515 2300981) triple23

theorem ray_weight23 : weight 2 3 rayCenter = 1 := by
  have h₂ : 2 ∣ rayCenter := by decide +kernel
  have pos : 0 < rayCenter := by decide +kernel
  have hn : value 2 3 rayCenter ≠ 0 := by
    intro hz
    have e : 0 ∈ divValues 2 3 rayCenter :=
      List.mem_map.mpr ⟨rayCenter/2,mem_divisions.mpr
        ⟨2,by simp,by decide,pos,h₂,rfl⟩,ray_quotients23.1⟩
    exact ((IMark.Long.Tracks.real_zero_iff (by decide) (by decide)
      (show 3 ≤ rayCenter by decide +kernel)).mp hz).2.2 e
  have := mt weight_pos.mp (not_not_intro ray_quotients23.1)
  rw [weight_eq hn,half_exact h₂,Nat.mod_eq_zero_of_dvd h₂]
  omega

theorem triple_weight23 : weight 2 3 (3*rayCenter) = 0 := by
  have := mt weight_pos.mp (not_not_intro triple_center_zero23)
  omega

/-- An immediate zero quotient can coexist with a long delay. -/
theorem ray_center_delay23 (c : Nat) :
    weight 2 3 rayCenter = 1 ∧
    (LocalBound 2 3 rayCenter c ↔ 945032 ≤ c) ∧
    (FullBound 2 3 rayCenter c ↔ 945034 ≤ c) := by
  have hz := ((ray_zero_range23 rayCenter).mpr (by decide +kernel)) c
  have ht := ((ray_full_range23 rayCenter).mpr (by decide +kernel)) c
  rw [show rayStart+3149506 = rayCenter+945032 by decide +kernel] at hz
  rw [show rayStart+3149508 = rayCenter+945034 by decide +kernel] at ht
  exact ⟨ray_weight23,hz.trans (by omega),ht.trans (by omega)⟩

/-- Even a genuine losing start can have a long numerical delay. -/
theorem triple_center_delay23 (c : Nat) :
    weight 2 3 (3*rayCenter) = 0 ∧
    (LocalBound 2 3 (3*rayCenter) c ↔ 1625120 ≤ c) ∧
    (FullBound 2 3 (3*rayCenter) c ↔ 1625128 ≤ c) := by
  have hz := ((triple_zero_range23 (3*rayCenter)).mpr (by decide +kernel)) c
  have ht := ((triple_full_range23 (3*rayCenter)).mpr (by decide +kernel)) c
  rw [show tripleStart+3926101 = 3*rayCenter+1625120 by decide +kernel] at hz
  rw [show tripleStart+3926109 = 3*rayCenter+1625128 by decide +kernel] at ht
  exact ⟨triple_weight23,hz.trans (by omega),ht.trans (by omega)⟩

end IMark.Long.Sparse
