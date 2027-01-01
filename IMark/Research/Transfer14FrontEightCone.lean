import IMark.Research.ProtectedGrid

/-!
# Propagation in two independent directions

Write Q n i j = ⌊n/(2^i 3^j)⌋. Suppose a signal at one heap forces
the same signal at the quotients specified by (a,b) and (c,d), as
long as the heap is admissible. If bc = ad+1 then the two vectors
generate every lattice point of an interior square of any given size.

The geometry uses arbitrary predicates. For the two starred games we
give an application where a small square of signals selects a protected
label. A square of side k plus a fixed margin then gives exponential
delay. No hypothesis of periodicity or exact divisibility enters the
geometric argument.
-/

namespace IMark.Long.Train.Cone

open Tracks ProtectedGrid

def Q (n i j : Nat) := n / 2^i / 3^j

def Box (P : Nat → Prop) (n A B : Nat) : Prop :=
  ∀ i j, i ≤ A → j ≤ B → P (Q n i j)

variable {n m i j a b c d A B k t u v : Nat} {P S : Nat → Prop}

@[simp] theorem Q.base (n : Nat) : Q n 0 0 = n := by simp [Q]

theorem Q.add (n i j a b : Nat) : Q (Q n i j) a b = Q n (i+a) (j+b) := by
  simp only [Q,Nat.div_div_eq_div_mul,Nat.pow_add]
  congr 1
  ac_rfl

theorem Box.base (h : Box P n A B) : P n := by simpa using h 0 0 (by omega) (by omega)

theorem Box.move (h : Box P n A B) (hi : i+a ≤ A) (hj : j+b ≤ B) :
    Box P (Q n i j) a b := by
  intro x y hx hy
  rw [Q.add]
  exact h _ _ (by omega) (by omega)

private theorem travel (move : ∀ n, P n → S n → S (Q n a b)) (h : Box P n A B)
    (start : S (Q n i j)) (hi : i+a*k ≤ A) (hj : j+b*k ≤ B) :
    S (Q n (i+a*k) (j+b*k)) := by
  induction k with
  | zero => simpa using start
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc] at hi hj
    have hp := h (i+a*k) (j+b*k) (by omega) (by omega)
    have hs := move _ hp (ih (by omega) (by omega))
    rw [Q.add] at hs
    rwa [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc,← Nat.add_assoc]

/-- Two directions with determinant −1 in the given order. -/
structure Basis where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  det : b*c = a*d+1

namespace Basis

variable (e : Basis)

def left (w : Nat) := e.a*(e.d*w)+e.c*(e.a*w)
def low (w : Nat) := e.b*(e.d*w)+e.d*(e.a*w)

/-- Inverse coordinates, translated to make both of them nonnegative. -/
theorem represent (hi : i ≤ k) (hj : j ≤ k) :
    ∃ x y, e.a*x + e.c*y = e.left k + i ∧ e.b*x + e.d*y = e.low k + j := by
  let x := e.d*(k-i)+e.c*j
  let y := e.a*(k-j)+e.b*i
  have hx : x+e.d*i = e.d*k+e.c*j := by
    unfold x
    rw [Nat.add_right_comm,← Nat.mul_add,Nat.sub_add_cancel hi]
  have hy : y+e.a*j = e.a*k+e.b*i := by
    unfold y
    rw [Nat.add_right_comm,← Nat.mul_add,Nat.sub_add_cancel hj]
  have key (w : Nat) : e.c*(e.b*w) = e.a*(e.d*w)+w := by
    rw [← Nat.mul_assoc,Nat.mul_comm e.c e.b,e.det,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  refine ⟨x,y,?_,?_⟩
  · apply Nat.add_right_cancel (m := e.a*(e.d*i)+e.c*(e.a*j))
    calc
      _ = e.a*(x+e.d*i)+e.c*(y+e.a*j) := by
        rw [Nat.mul_add e.a x (e.d*i),Nat.mul_add e.c y (e.a*j)]
        ac_rfl
      _ = _ := by rw [hx,hy,Nat.mul_add,Nat.mul_add,key]; unfold left; ac_rfl
  · apply Nat.add_right_cancel (m := e.b*(e.d*i)+e.d*(e.a*j))
    calc
      _ = e.b*(x+e.d*i)+e.d*(y+e.a*j) := by
        rw [Nat.mul_add e.b x (e.d*i),Nat.mul_add e.d y (e.a*j)]
        ac_rfl
      _ = _ := by
        rw [hx,hy,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm e.b e.c j,key]
        unfold low
        ac_rfl

def Room (P : Nat → Prop) (n k : Nat) :=
  Box P n (e.left k+k) (e.low k+k)

def Push (P S : Nat → Prop) :=
  ∀ x, P x → S x → S (Q x e.a e.b) ∧ S (Q x e.c e.d)

theorem propagate (step : e.Push P S) (h : e.Room P n k) (s : S n) :
    Box S (Q n (e.left k) (e.low k)) k k := by
  intro i j hi hj
  rw [Q.add]
  obtain ⟨x,y,hx,hy⟩ := e.represent hi hj
  have t : S (Q n 0 0) := by simpa
  have h₁ := travel (a := e.a) (b := e.b) (k := x) (fun m p r => (step m p r).1)
    h t (by omega) (by omega)
  simp only [Nat.zero_add] at h₁
  rw [← hx,← hy]
  exact travel (fun m p r => (step m p r).2) h h₁ (by omega) (by omega)

end Basis

/-- Locally admissible heaps initialize and transmit a signal. A fixed
square of signals chooses a zero and specifies the compatible labels
of its two immediate parents. The origin can be shifted, provided it
commutes with the two divisions on admissible heaps. -/
structure Test (u v : Nat) where
  basis : Basis
  width : Nat
  good : Nat → Prop
  signal : Nat → Prop
  origin : Nat → Nat
  label : Nat → Nat
  start : ∀ n, good n → value u v n = 0 → signal n
  push : basis.Push good signal
  select : ∀ n, good n → Box signal n width width →
    Lane u v (origin n) 4 (label n) ∧
    origin n/2 = origin (n/2) ∧ origin n/3 = origin (n/3) ∧
    flank (2*u) (label n) (2*label (n/2)) ∧
    flank (2*u) (label n) (3*label (n/3))

namespace Test

variable (T : Test u v)

private theorem mark (h : Box T.good n (k+T.width) (k+T.width))
    (s : Box T.signal n (k+T.width) (k+T.width)) :
    Marked u v k (T.origin n) (T.label n) := by
  induction k generalizing n with
  | zero =>
    rw [Marked]
    exact (T.select n h.base (by simpa using s)).1
  | succ k ih =>
    have z : Box T.signal n T.width T.width :=
      fun i j hi hj => s i j (by omega) (by omega)
    obtain ⟨lane,h₂,h₃,f₂,f₃⟩ := T.select n h.base z
    rw [Marked,h₂,h₃]
    refine ⟨lane,_,_,?_,?_,f₂,f₃⟩
    · have eq : n/2 = Q n 1 0 := by simp [Q]
      rw [eq]
      exact ih (h.move (by omega) (by omega)) (s.move (by omega) (by omega))
    · have eq : n/3 = Q n 0 1 := by simp [Q]
      rw [eq]
      exact ih (h.move (by omega) (by omega)) (s.move (by omega) (by omega))

theorem marked (h : T.basis.Room T.good n (k+T.width)) (z : value u v n = 0) :
    ∃ m r, Marked u v k m r := by
  have s := T.basis.propagate T.push h (T.start n (Box.base h) z)
  refine ⟨_,_,T.mark ?_ s⟩
  exact Box.move h (by omega) (by omega)

theorem bound (g : Rank.Star u v) (hc : PaperBound u v c)
    (h : T.basis.Room T.good n (k+2+T.width)) (z : value u v n = 0) :
    4*2^k < c+44 := by
  obtain ⟨_,_,m⟩ := T.marked h z
  exact m.bound g hc

theorem no_bound (g : Rank.Star u v)
    (h : ∀ k, ∃ n, T.basis.Room T.good n (k+T.width) ∧ value u v n = 0) :
    ¬ ∃ c, PaperBound u v c := by
  apply ProtectedGrid.Deep.no_bound _ g
  intro k
  obtain ⟨n,hn,z⟩ := h k
  exact T.marked hn z

end Test
end IMark.Long.Train.Cone
