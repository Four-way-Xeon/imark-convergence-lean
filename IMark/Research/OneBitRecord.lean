import IMark.Research.OneBitScan
import IMark.Research.SparseFlip

/-!
# Short records from long certified paths

Keep 100 input bits, 100 reference bits, and the xor of the two
traces from a chosen delay to their last possible disagreement.
The old certificates supply the traces. Their input, recurrence,
selected bits and alignment are all checked by reduction.
-/

namespace IMark.Long.OneBit.Batch

open Rank Sparse

variable {u v n k a offset threshold ds x y i b : Nat}

structure Record where
  input : Nat
  truth : Nat
  later : Nat

def Record.Correct (r : Record) (u v b threshold : Nat) : Prop :=
  Reads u v b r.input ∧ Truth u v b r.truth ∧ EndWord u v b threshold r.later

def Record.check (u v a n offset threshold : Nat) (p q : Window)
    (x y : Nat) (r : Record) :=
  let b := a-a%6
  let w := n+v+a%6
  let d := signals b w p q >>> (a%6)
  covers b w 2 p && covers b w 3 q &&
    runOK u v (n+v) d x && runOK u v (n+v) d y &&
    x.testBit (v-1) && !y.testBit (v-1) &&
    (d >>> offset) % 2^100 == r.input &&
    (y >>> offset) % 2^100 == r.truth &&
    ((x ^^^ y) >>> (offset+threshold)) % 2^(n-(offset+threshold)) == r.later

private theorem follow (g : Star u v) (ha : v ≤ a) (hd : Gates u v a (n+v) ds)
    (ok : runOK u v (n+v) ds x = true) (hi : i < n) :
    x.testBit i = bit 0 (trial u v a x) (a+i) := by
  rw [bit,Bool.eq_iff_iff,decide_eq_true_eq]
  apply run_sound (r := 0) g.pos.1 g.pos.2 hd ok (trial_legal g.pos.1 g.pos.2 ha x).1
    _ (by omega) (by omega)
  intro j hj
  rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  cases x.testBit (0+j) <;> simp_all

theorem Record.sound (u v a n k offset threshold : Nat) (p q : Window)
    (x y : Nat) (r : Record) (hp : Known u v p) (hq : Known u v q)
    (ok : check u v a n offset threshold p q x y r = true)
    (big : offset+100 ≤ n ∧ 36 ≤ threshold) (h : Flip u v a n k) :
    r.Correct u v (a+offset) threshold := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h₂,h₃⟩,left⟩,right⟩,first⟩,second⟩,inputs⟩,truth⟩,last⟩ := ok
  have enough := h.valid
  have g := h.game
  have size : v ≤ 4 ∧ cut u ≤ 10 := by
    unfold cut
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have raw := incoming (by omega) (by omega) hp hq h₂ h₃
  have hd : Gates u v a (n+v)
      (signals (a-a%6) (n+v+a%6) p q >>> (a%6)) := by
    intro j hj
    rw [Nat.testBit_shiftRight,raw _ (by omega),show a-a%6+(a%6+j) = a+j by omega]
  have hf := (trial_legal g.pos.1 g.pos.2 (show v ≤ a by omega) x).1
  have hg := (trial_legal g.pos.1 g.pos.2 (show v ≤ a by omega) y).1
  have ht := real_follows g.pos.1 g.pos.2 a
  have firstSeed : trial u v a x (a+(v-1)) = 0 := by
    have := g.pos
    rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left,first]
    rfl
  have secondSeed : trial u v a y (a+(v-1)) ≠ 0 := by
    have := g.pos
    rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left,second]
    decide
  have matchesTruth (m : Nat) (hm : 10 ≤ m) (hi : m < n) :
      y.testBit m = trueBit u v (a+m) := by
    have no := (h.inverse _ ht).mp h.truth
    have eq := h.split _ _ hg ht (iff_of_false secondSeed no) (a+m) (by omega)
    rw [follow g (by omega) hd right hi,trueBit,bit,bit,Bool.eq_iff_iff,
      decide_eq_true_eq,decide_eq_true_eq]
    exact eq
  refine ⟨?_,?_,bit 0 (trial u v a x),trueBit u v,a,a+(n-1),
    zero_tracks hf,zero_tracks ht,by omega,by omega,?_,?_⟩
  · intro j hj
    rw [← inputs,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      Bool.eq_iff_iff,gates,block,decide_eq_true_eq]
    simp only [hj,decide_true,Bool.true_and,hd _ (show offset+j < n+v by omega)]
    simp [Nat.add_assoc]
  · intro j lo hi
    rw [← truth,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,
      matchesTruth _ (by omega) (by omega),Nat.add_assoc]
    simp [hi]
  · intro same
    have err : trial u v a x (a+(n-1)) = 0 := by
      rw [trueBit,bit,bit,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq] at same
      exact same.mpr h.truth
    exact (h.inverse _ hf).mp err firstSeed
  intro j
  rw [← last,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.testBit_xor,
    show a+offset+threshold+j = a+(offset+threshold+j) by omega]
  by_cases small : j < n-(offset+threshold)
  · rw [follow g (by omega) hd left (show offset+threshold+j < n by omega),
      matchesTruth _ (by omega) (by omega)]
    simp [small]
  have same := h.tail _ _ hf ht (a+(offset+threshold+j)) (by omega)
  simp [small,trueBit,bit,same]

end IMark.Long.OneBit.Batch
