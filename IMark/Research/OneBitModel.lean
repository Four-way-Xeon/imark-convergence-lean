import IMark.Research.OneBitClause
import IMark.Research.OneBitMasks

/-!
# The two panels of a hypothetical counterexample

The first panel starts at a multiple of 36. The second starts at
that same multiple plus the delay rounded down to a multiple of 36.
The remaining shift, from 0 to 35, is shared by the sixty tests.
-/

namespace IMark.Long.OneBit

open Rank Rank.Transfer.Check SplitCount

variable {s : Spec} {i j k l n r t d : Nat} {f : Env} {c : Clause}

theorem after (p : Panel s) (tail : Env) (i : Nat) :
    p.extend (fun q => tail (q-1)) (stride+i) = tail i := by
  simp only [Panel.extend,stride,ite_eq_right (by omega : ¬ 7425+i-1 < 28*256),
    ite_eq_right (by omega : ¬ 7425+i-1 < 29*256),
    show 7425+i-1-29*256+1-1 = i by omega]

theorem after_clause (p : Panel s) (h : Holds f c) :
    Holds (p.extend (fun q => f (q-1))) (c <<< (2*stride)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨stride+k,?_⟩
  rw [after,Nat.testBit_shiftLeft]
  cases val : f k <;> simp only [val,Bool.false_eq_true,↓reduceIte] at hk ⊢
  · simpa only [decide_eq_true (show 2*stride ≤ 2*(stride+k)+1 by omega), Bool.true_and,
      show 2*(stride+k)+1-2*stride=2*k+1 by omega] using hk
  simpa only [decide_eq_true (show 2*stride ≤ 2*(stride+k) by omega), Bool.true_and,
    show 2*(stride+k)-2*stride=2*k by omega] using hk

theorem any_ok {addr : Nat → Nat} (hk : k < n) (hit : f (addr k) = true) :
    Holds f (anyAt addr n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [anyAt,holds_union,holds_pos]
    by_cases e : k = n
    · exact .inr (e ▸ hit)
    exact .inl (ih (by omega))

structure Witness (s : Spec) where
  src : Panel s
  dst : Panel s
  width : s.width = 36
  correct : src.g = value s.u s.v
  last : Nat
  later : src.base+61 ≤ last
  split : ∀ j, j ≤ 60 → ∃ k, k < 2^s.v ∧ pickBit s.u s.v (src.base+j) last k = true
  shift : Nat
  small : shift < 36
  kind : Kind
  transfer : ∀ j, j < 60 →
    ¬ (dst.f (dst.base+(j+shift)) = 0 ↔ dst.g (dst.base+(j+shift)) = 0) →
      predicted s.u s.v (src.base+j) last = other kind s.u s.v (src.base+j) last

namespace Witness

variable (w : Witness s)

include w in
theorem star : Star s.u s.v := w.src.ok.1

include w in
theorem sizes : s.v ≤ 4 ∧ 2^s.v ≤ 16 := by
  have h := w.star
  rcases h with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> decide

def aux (n : Nat) : Bool :=
  if n < 257 then gates s.u s.v (w.src.base+(n-1)+s.v)
  else if n < 2305 then pickBit s.u s.v (w.src.base+(n-257)/16) w.last ((n-257)%16)
  else if n = 2306 then decide (w.kind = .ones)
  else if n = 2307 then decide (w.kind = .next)
  else decide (w.shift = n-2310)

def back : Env := w.dst.extend (fun q => w.aux (q-1))
def env : Env := w.src.extend (fun q => w.back (q-1))

theorem read_aux (n : Nat) : w.env (2*stride+n) = w.aux n := by
  rw [show 2*stride+n = stride+(stride+n) by omega,env,after,back,after]

theorem read_gate (hj : j < 60) :
    w.env (gate j) = gates s.u s.v (w.src.base+j+s.v) := by
  rw [gate,Nat.add_assoc,w.read_aux,aux,ite_eq_left (by omega : 1+j < 257)]
  simp

theorem read_pick (hj : j ≤ 60) (hk : k < 2^s.v) :
    w.env (pick j k) = pickBit s.u s.v (w.src.base+j) w.last k := by
  have := w.sizes
  rw [pick,show 2*stride+257+16*j+k = 2*stride+(257+16*j+k) by omega,w.read_aux,aux,
    ite_eq_right (by omega : ¬ 257+16*j+k < 257),ite_eq_left (by omega : 257+16*j+k < 2305),
    show (257+16*j+k-257)/16=j by omega,show (257+16*j+k-257)%16=k by omega]

theorem read_phase (r : Nat) : w.env (phase r) = decide (w.shift = r) := by
  rw [phase,Nat.add_assoc,w.read_aux,aux,ite_eq_right (by omega : ¬ 2310+r < 257),
    ite_eq_right (by omega : ¬ 2310+r < 2305),ite_eq_right (by omega : ¬ 2310+r = 2306),
    ite_eq_right (by omega : ¬ 2310+r = 2307),Nat.add_sub_cancel_left]

theorem read_one : w.env (mode 1) = decide (w.kind = .ones) := by
  rw [mode,Nat.add_assoc,w.read_aux];rfl

theorem read_next : w.env (mode 2) = decide (w.kind = .next) := by
  rw [mode,Nat.add_assoc,w.read_aux];rfl

theorem read_off (hi : i < 95) :
    w.env (off i) = decide (¬ (w.dst.f (w.dst.base+i) = 0 ↔ w.dst.g (w.dst.base+i) = 0)) := by
  have := w.dst.large
  rw [off,env,after,back,w.dst.read_err _ (by omega),show w.dst.base-4+(4+i)=w.dst.base+i by omega]

theorem read_source (hi : i < 64) :
    w.env (col 1 (4+i)) = trueBit s.u s.v (w.src.base+i) := by
  rw [env,w.src.read _ (by decide) (by omega),w.src.heap_eq (by decide) (by omega)]
  simp [Panel.game,w.correct,den,trueBit,bit]

theorem read_parent (hj : j < 60) (hd : d=2 ∨ d=3) (dv : d ∣ j+s.v) :
    w.env (Plan.parentBit s j d) =
      decide (value s.u s.v ((w.src.base+j+s.v)/d) = 0) := by
  have := w.sizes
  have good : s.reads 1 (4+(j+s.v)) d := by
    refine ⟨?_,by simpa using dv⟩
    unfold Spec.Active
    rw [w.width]
    rcases hd with rfl|rfl <;> decide
  have e := w.src.at_quotient (fun q => w.back (q-1)) (by decide : 1 ≤ 27)
    (by omega : 4 ≤ 4+(j+s.v)) (by omega) good hd
  rw [w.src.heap_eq (by decide) (by omega)] at e
  simpa only [env,Plan.parentBit,before,Nat.add_sub_cancel_left,den,
    show max 1 1 = 1 by decide,Nat.div_one,Nat.add_assoc,show parent 1 d = d by simp [parent,den]]
    using e

end Witness
end IMark.Long.OneBit
