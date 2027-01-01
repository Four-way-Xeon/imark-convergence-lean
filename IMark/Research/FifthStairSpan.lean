import IMark.Research.FifthStairBridge

/-!
# The same interval map works at every height

A Link includes the end labels but the transformation omits both
endpoints. The concrete passage from one multiple to the next uses
the left endpoint exactly once.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {k q r : Nat} {b : Bool}

structure Link (t : Kind) (k : Nat) (b : Bool) (q r : Nat) : Prop where
  pos : 0<q
  lt : q+1<r
  front : letter t k q=tip t b
  back : letter t k r=tip t (!b)
  mid : ∀ p x, inside t k p q r x=bridge t b p x

theorem digit_ok (t : Kind) (k : Nat) : jump t < d t k := by
  have := digits t
  have := large t k
  omega

private theorem make_link (h : q<r)
    (lo : child t (letter t k q) (jump t)=tip t b)
    (hi : child t (letter t k r) (jump t)=tip t (!b))
    (tail : ∀ p x, Stable t p (letter t k q) (jump t+1) x)
    (map : ∀ p x, growMap t p (letter t k q) (letter t k r)
        (inside t k (up p) q r) x=bridge t b p x) :
    Link t k b (d t k*q+jump t) (d t k*r+jump t) := by
  have big := large t k
  have gj := digits t
  have diff := Nat.mul_le_mul_left (d t k) (show q+1≤r from h)
  rw [Nat.mul_succ] at diff
  refine ⟨by omega,by omega,(at_digit q (digit_ok t k)).trans lo,
    (at_digit r (digit_ok t k)).trans hi,?_⟩
  intro p x
  rw [grow h (digit_ok t k),← map p x]
  unfold growMap
  rw [← suffix_ok k (by omega) (tail p x)]
  rfl

theorem base_link (hk : Chosen t k) (i : Edge) :
    Link t k (oddEdge i) (index (d t k) (jump t) (left t i) 0)
      (index (d t k) (jump t) (right t k i) 0) := by
  apply make_link (edges_lt _ _ _)
  · rw [left_same hk]
    exact (lead_jump t i).1
  · rw [right_same hk]
    exact (lead_jump t i).2
  · rw [left_same hk]
    exact lead_ok t i
  intro p x
  have eq : inside t k (up p) (left t i) (right t k i)=
      inside t 0 (up p) (left t i) (right t 0 i) :=
    funext (gap_same hk i _ ((by decide +kernel : ∀ r : Level, 0<(up r).val) p))
  rw [eq,left_same hk,right_same hk]
  exact base_eq t i p x

theorem Link.next (h : Link t k b q r) :
    Link t k b (d t k*q+jump t) (d t k*r+jump t) := by
  apply make_link (by have := h.lt;omega)
  · rw [h.front,tip_jump]
  · rw [h.back,tip_jump]
  · rw [h.front]
    exact tip_ok t b
  intro p x
  rw [h.front,h.back,show inside t k (up p) q r=bridge t b (up p) from funext (h.mid _)]
  exact bridge_eq t b p x

theorem link (hk : Chosen t k) (i : Edge) (h : Nat) :
    Link t k (oddEdge i) (index (d t k) (jump t) (left t i) h)
      (index (d t k) (jump t) (right t k i) h) := by
  induction h with
  | zero => exact base_link hk i
  | succ h ih => exact ih.next

theorem wrap (d j c h : Nat) : index d j (d*c+j) h=index d j c (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [index,ih];rfl

theorem links14 (hk : Chosen t k) (ht : u t=1) (h : Nat) :
    Link t k false (index (d t k) 1 2 h) (index (d t k) 1 5 h) ∧
    Link t k true (index (d t k) 1 5 h) (index (d t k) 1 2 (h+1)) := by
  have a := link hk 0 h
  have z := link hk 1 h
  rw [show jump t=1 by rw [jump,ht],show left t 0=2 by rw [left,ht];rfl,
    show right t k 0=5 by rw [right,ht];rfl] at a
  rw [show jump t=1 by rw [jump,ht],show left t 1=5 by rw [left,ht];rfl,
    show right t k 1=d t k*2+1 by rw [right,ht];rfl,wrap] at z
  exact ⟨a,z⟩

theorem links23 (hk : Chosen t k) (ht : u t=2) (h : Nat) :
    Link t k false (index (d t k) 3 1 h) (index (d t k) 3 3 h) ∧
    Link t k true (index (d t k) 3 3 h) (index (d t k) 3 5 h) ∧
    Link t k false (index (d t k) 3 5 h) (index (d t k) 3 7 h) ∧
    Link t k true (index (d t k) 3 7 h) (index (d t k) 3 1 (h+1)) := by
  have a := link hk 0 h
  have z := link hk 1 h
  have c := link hk 2 h
  have f := link hk 3 h
  simp only [show jump t=3 by rw [jump,ht],left,right,ht,show ¬(2:Nat)=1 by decide,
    ↓reduceIte] at a z c f
  rw [wrap] at f
  exact ⟨a,z,c,f⟩

def passage (t : Kind) (b : Bool) (x : Code) :=
  bridge t b 0 (effect t 0 (tip t b) x)

theorem Link.travel (h : Link t k b q r) (x : Raw t) :
    steps (stream t k) (d t k*q) (d t k*r-d t k*q) x =
      decode t (passage t b (encode t x)) := by
  have lt := h.lt
  rw [← Nat.mul_sub,scan_blocks h.pos (by omega),
    show r-q=1+(r-(q+1)) by omega,scan_add]
  change decode t (inside t k 0 q r (effect t 0 (letter t k q) (encode t x)))=_
  rw [h.mid,h.front]
  rfl

end IMark.Driven.Fifth.Stair
