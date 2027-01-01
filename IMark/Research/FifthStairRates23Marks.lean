import IMark.Research.FifthStairRates23Blocks

/-!
# Numerators, denominators and sharp constants

The upper score is q*F(a)-p*a. The lower score is p*a-q*F(a).
Its sharp constants in this family are negative, so downGap and
tailGap store their absolute values. Rates are given in the stated
normalization. The base-six fractions are in lowest terms.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

def upNum (d : Nat) := if d=6 then 5 else (d-1)*(3*d-4)
def upDen (d : Nat) := if d=6 then 2 else 7*d-4
def downNum (d : Nat) := if d=6 then 5 else 2*(d-1)
def downDen (d : Nat) := if d=6 then 19 else 5*d-2

def upConstant (d : Nat) := if d=6 then 370 else 33*d^3+15*d^2-5*d-4
def downGap (d : Nat) := if d=6 then 1621 else 56*d^2-14
def tailGap (d : Nat) := if d=6 then 1693 else 56*d^2-14
def cutoff (d : Nat) := if d=6 then 148 else 0

def upScore (d : Nat) (F : Nat → Nat) (a : Nat) : Int :=
  ((upDen d*F a:Nat):Int)-((upNum d*a:Nat):Int)

def downScore (d : Nat) (F : Nat → Nat) (a : Nat) : Int :=
  ((downNum d*a:Nat):Int)-((downDen d*F a:Nat):Int)

def TopHit (d a : Nat) : Prop :=
  if d=6 then ∃ h, a+50=A d h else ∃ h, a+11*d+2=D d h

def BottomHit (d a : Nat) : Prop :=
  if d=6 then a=147 else ∃ h, a+8*d+3=C d h

/-- This records every equality, including one before the tail starts. -/
def LateHit (d a : Nat) : Prop :=
  if d=6 then a=144 ∨ ∃ h, a+69=D d h else ∃ h, a+8*d+3=C d h

theorem positive (hd : 6 ≤ d) : 0 < upDen d ∧ 0 < downDen d := by
  unfold upDen downDen
  split <;> omega

theorem top_often (hd : 6 ≤ d) (N : Nat) : ∃ a, N ≤ a ∧ TopHit d a := by
  obtain ⟨ma,x,y,z,_⟩ := gaps hd N
  unfold TopHit
  split
  · exact ⟨A d N-50,by omega,N,by omega⟩
  exact ⟨D d N-(11*d+2),by omega,N,by omega⟩

theorem late_often (hd : 6 ≤ d) (N : Nat) : ∃ a, N ≤ a ∧ LateHit d a := by
  obtain ⟨ma,x,y,z,_⟩ := gaps hd N
  unfold LateHit
  split
  · exact ⟨D d N-69,by omega,.inr ⟨N,by omega⟩⟩
  exact ⟨C d N-(8*d+3),by omega,N,by omega⟩

section
variable {p q w X Z t E : Nat}

private theorem balance (eq : a+w=Z+1) :
    q*(Z+1)+(p+q)*t+p*a = q*w+(p+q)*(a+t) := by
  rw [← eq]
  grind

theorem top_strict (eq : a+w=Z+1) (left : X ≤ a+t)
    (cap : q*(Z+1)+(p+q)*t < (p+q)*X+E) : q*w < p*a+E := by
  have := balance (q:=q) (p:=p) (t:=t) eq
  have := Nat.mul_le_mul_left (p+q) left
  omega

theorem top_edge (eq : a+w=Z+1) (left : X ≤ a+t) (pos : 0 < q)
    (cap : q*(Z+1)+(p+q)*t = (p+q)*X+E) :
    q*w ≤ p*a+E ∧ (q*w=p*a+E ↔ a+t=X) := by
  have := balance (q:=q) (p:=p) (t:=t) eq
  have := Nat.mul_le_mul_left (p+q) left
  refine ⟨by omega,?_,?_⟩
  · intro same
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p+q) (by omega)
  intro hit
  rw [← hit] at cap
  omega

theorem bottom_strict (eq : a+w=Z+1) (right : a+t ≤ X)
    (cap : (p+q)*X+E < q*(Z+1)+(p+q)*t) : p*a+E < q*w := by
  have := balance (q:=q) (p:=p) (t:=t) eq
  have := Nat.mul_le_mul_left (p+q) right
  omega

theorem bottom_edge (eq : a+w=Z+1) (right : a+t ≤ X) (pos : 0 < q)
    (cap : (p+q)*X+E = q*(Z+1)+(p+q)*t) :
    p*a+E ≤ q*w ∧ (p*a+E=q*w ↔ a+t=X) := by
  have := balance (q:=q) (p:=p) (t:=t) eq
  have := Nat.mul_le_mul_left (p+q) right
  refine ⟨by omega,?_,?_⟩
  · intro same
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p+q) (by omega)
  intro hit
  rw [← hit] at cap
  omega

end

end IMark.Driven.Fifth.Stair.Second
