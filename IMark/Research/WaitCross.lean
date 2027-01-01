import IMark.Research.WaitBasic

/-!
# The descent through rational slopes

At a first downward crossing of p/q the previous wait is on the
upper side with integral error strictly below p+q. No hypothesis
on the arithmetic of the division options is used.
-/

namespace IMark.Driven.Joint

variable {F : Nat → Nat} {p q r s t v B C D : Nat}

/-- An arbitrarily late hit on a strip of fixed integral width. -/
def Hits (F : Nat → Nat) (p q B : Nat) :=
  ∀ A, ∃ a, A≤a ∧ q*F a≤p*a+B ∧ p*a≤q*F a+B

/-- Approximation to arbitrarily small *relative* error, expressed
without real numbers. After division by q*a the tolerance is 1/(k*q). -/
def LimitRatio (F : Nat → Nat) (p q : Nat) :=
  0<q ∧ ∀ k A, ∃ a, A≤a ∧ k*(q*F a)≤k*(p*a)+a ∧ k*(p*a)≤k*(q*F a)+a

theorem Hits.limit (h : Hits F p q B) (pos : 0<q) : LimitRatio F p q := by
  refine ⟨pos,?_⟩
  intro k A
  obtain ⟨a,ha,l,r⟩ := h (A+k*B)
  have m := Nat.mul_le_mul_left k l
  have n := Nat.mul_le_mul_left k r
  rw [Nat.mul_add] at m n
  exact ⟨a,by omega,by omega,by omega⟩

private theorem compare {a : Nat} (l : q*F a≤p*a+B) (h : r*a≤s*F a+C) :
    r*q*a≤p*s*a+(s*B+q*C) := by
  have x := Nat.mul_le_mul_left s l
  have y := Nat.mul_le_mul_left q h
  rw [Nat.mul_add,Nat.mul_left_comm s q,Nat.mul_left_comm s p] at x
  rw [Nat.mul_add,Nat.mul_left_comm q r] at y
  rw [Nat.mul_assoc r q,Nat.mul_assoc p s]
  omega

private theorem strip {x y : Nat} (h : ∀ A, ∃ a, A≤a ∧ x*a≤y*a+B) : x≤y := by
  obtain ⟨a,ha,e⟩ := h (B+1)
  by_cases gt : y<x
  · have t := Nat.mul_le_mul_right a gt
    rw [Nat.succ_mul] at t
    omega
  omega

theorem Lower.le_upper (l : Lower F p q B) (h : Upper F r s C) : p*s≤r*q := by
  apply strip (B:=q*C+s*B)
  intro A
  obtain ⟨a,le,big⟩ := h.2.2 A
  exact ⟨a,le,compare (h.2.1 a) (l.2.1 a)⟩

theorem Upper.minimal (h : Upper F p q B) (cap : ∀ a, s*F a≤r*a+C) : p*s≤r*q := by
  apply strip (B:=q*C+s*B)
  intro A
  obtain ⟨a,le,big⟩ := h.2.2 A
  exact ⟨a,le,compare (cap a) big⟩

theorem Lower.maximal (l : Lower F p q B) (base : ∀ a, r*a≤s*F a+C) : r*q≤p*s := by
  apply strip (B:=s*B+q*C)
  intro A
  obtain ⟨a,le,small⟩ := l.2.2 A
  exact ⟨a,le,compare small (base a)⟩

theorem cross (drop : ∀ a, F a≤F (a+1)+1)
    (high : ∀ A, ∃ a, A≤a ∧ p*a≤q*F a)
    (low : ∀ A, ∃ a, A≤a ∧ q*F a<p*a) (A : Nat) :
    ∃ a, A≤a ∧ p*a≤q*F a ∧ q*F a<p*a+(p+q) := by
  obtain ⟨x,le,up⟩ := high A
  obtain ⟨y,⟨hy,small⟩,first⟩ := least (P:=fun y => x≤y ∧ q*F y<p*y) (low x)
  have ne : x≠y := by intro h;subst y;omega
  obtain ⟨a,rfl⟩ : ∃ a, y=a+1 := ⟨y-1,by omega⟩
  refine ⟨a,by omega,Nat.le_of_not_gt (fun h => ?_),?_⟩
  · have := first a ⟨by omega,h⟩
    omega
  have d := Nat.mul_le_mul_left q (drop a)
  rw [Nat.mul_succ] at d small
  omega

private theorem strict_high (h : Upper F r s B) (lt : p*s<r*q) (A : Nat) :
    ∃ a, A≤a ∧ p*a≤q*F a := by
  obtain ⟨a,ha,big⟩ := h.2.2 (A+q*B+1)
  refine ⟨a,by omega,Nat.le_of_not_gt (fun lo => ?_)⟩
  have comp := compare (p:=p) (q:=q) (B:=0) (Nat.le_of_lt lo) big
  rw [Nat.mul_zero] at comp
  have t := Nat.mul_le_mul_right a lt
  rw [Nat.succ_mul] at t
  omega

private theorem strict_low (l : Lower F r s B) (lt : r*q<p*s) (A : Nat) :
    ∃ a, A≤a ∧ q*F a<p*a := by
  obtain ⟨a,ha,small⟩ := l.2.2 (A+q*B+1)
  refine ⟨a,by omega,Nat.lt_of_not_ge (fun hi => ?_)⟩
  have comp := compare (r:=p) (s:=q) (C:=0) small hi
  rw [Nat.mul_zero] at comp
  have t := Nat.mul_le_mul_right a lt
  rw [Nat.succ_mul] at t
  omega

theorem between (drop : ∀ a, F a≤F (a+1)+1)
    (l : Lower F p q B) (h : Upper F r s C) (left : p*v<t*q) (right : t*s<r*v) :
    ∀ A, ∃ a, A≤a ∧ t*a≤v*F a ∧ v*F a<t*a+(t+v) :=
  cross drop (strict_high h right) (strict_low l left)

end IMark.Driven.Joint
