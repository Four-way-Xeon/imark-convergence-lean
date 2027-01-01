import IMark.Research.FifthStairSpan
import IMark.Research.FifthStairEnds

/-!
# Concatenating exact trajectories with absolute endpoints

A run from m to n reads updates in [m,n). A list of outputs before
a marker describes a bounded number of entire divisor blocks.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k n m a q r i j e : Nat} {x y z : Raw t} {b : Bool}

structure Run (t : Kind) (k m n : Nat) (x y : Raw t) : Prop where
  le : m≤n
  eq : steps (stream t k) m (n-m) x=y

theorem Run.trans (h : Run t k m n x y) (g : Run t k n a y z) :
    Run t k m a x z := by
  have := h.le
  have := g.le
  refine ⟨by omega,?_⟩
  rw [show a-m=(n-m)+(a-n) by omega,steps_add,h.eq,Nat.add_sub_of_le h.le,g.eq]

theorem Run.until (h : Run t k m n x y) (ha : a+v t=n) :
    Until t k m a x=y := by rw [Until,ha,h.eq]

theorem Link.run (h : Link t k b q r) (x : Raw t) :
    Run t k (d t k*q) (d t k*r) x (decode t (passage t b (encode t x))) :=
  ⟨Nat.mul_le_mul_left _ (by have := h.lt;omega),h.travel x⟩

def stop (t : Kind) (b : Bool) (i : Nat) (x : Code) :=
  Nat.repeat (plain t) i (gate t (out t (tip t b)) (decode t x))

theorem stop_run (hq : 0<q) (ht : letter t k q=tip t b) (hi : i<d t k) (x : Code) :
    Run t k (d t k*q) (d t k*q+(i+1)) (decode t x) (stop t b i x) := by
  refine ⟨by omega,?_⟩
  rw [Nat.add_sub_cancel_left,initial hq _ hi,ht];rfl

theorem pure_segment (q : Nat) (ha : 0<a) (hi : a+i≤d t k) (x : Raw t) :
    steps (stream t k) (d t k*q+a) i x=Nat.repeat (plain t) i x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [steps,Function.comp_apply,ih (by omega),Nat.add_assoc,
      free_step q (by omega) (by omega)]
    rfl

theorem just_before (hq : 0<q) (hi : i<d t k) (x : Raw t) :
    Run t k (d t k*q-i) (d t k*q) x (Nat.repeat (plain t) i x) := by
  have e : d t k*q=d t k*(q-1)+d t k := by
    rw [← Nat.mul_succ,show (q-1).succ=q by omega]
  refine ⟨by omega,?_⟩
  rw [show d t k*q-(d t k*q-i)=i by omega,show d t k*q-i=d t k*(q-1)+(d t k-i) by omega]
  exact pure_segment _ (by omega) (by omega) x

theorem just_after (q : Nat) (x : Raw t) :
    Run t k (d t k*q+1) (d t k*(q+1)) x (Nat.repeat (plain t) (d t k-1) x) := by
  have hd := large t k
  rw [Nat.mul_succ]
  refine ⟨by omega,?_⟩
  rw [show d t k*q+d t k-(d t k*q+1)=d t k-1 by omega]
  exact pure_segment _ (by omega) (by omega) x

def sample (t : Kind) (z : Nat) : Letter :=
  if z=0 then 0 else if z=1 then (if u t=1 then 1 else 2) else if z=2 then 4 else if small t then 6 else 11

theorem sample_ok : ∀ t : Kind, ∀ s : Letter, ∀ x : Code,
    effect t 0 s x=effect t 0 (sample t (out t s)) x := by decide +kernel

def readList (t : Kind) (l : List Nat) (a : Nat) (x : Code) : Nat → Code
  | 0 => x
  | i+1 => effect t 0 (sample t l[a+i]!) (readList t l a x i)

structure Before (t : Kind) (k q e : Nat) (l : List Nat) : Prop where
  big : e<q
  vals : ∀ i, i<e → out t (letter t k (q-e+i))=l[i]!

variable {l : List Nat}

theorem Before.read (h : Before t k q e l) (ha : a+i≤e) (x : Code) :
    scan t k 0 (q-e+a) x i=readList t l a x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [scan,ih (by omega),Nat.add_assoc,sample_ok,h.vals (a+i) (by omega),readList]

def prior (t : Kind) (l : List Nat) (e a : Nat) (x : Raw t) :=
  readList t l a (encode t x) (e-a)

theorem Before.run (h : Before t k q e l) (ha : a<e) (x : Raw t) :
    Run t k (d t k*(q-e+a)) (d t k*q) x (decode t (prior t l e a x)) := by
  have big := h.big
  refine ⟨Nat.mul_le_mul_left _ (by omega),?_⟩
  rw [← Nat.mul_sub,show q-(q-e+a)=e-a by omega,scan_blocks (by omega) (by omega),
    h.read (by omega)]
  rfl

end IMark.Driven.Fifth.Stair
