import IMark.Research.WaitOptimal
import IMark.Research.WaitSlope

/-!
# Optimal additive constants for both optimal rates

For n states the dynamic programs need n digits for the maximum
over all inputs and 5n+1 for its limiting value. The limiting value
is an exact bound from the first coordinate b^(3n+1) onwards.
-/

namespace IMark.Driven.Joint.Slope

open Height
variable {b n p q : Nat} {Q : Type} {F : Nat → Nat}

def edge (hi : Bool) (r : Rate) : Line :=
  if hi then ⟨-(r.1:Int),r.2⟩ else ⟨r.1,-(r.2:Int)⟩

theorem score_upper (a c p q : Nat) :
    value (edge true (p,q)) a c=(q*c:Nat)-((p*a:Nat):Int) := by
  simp only [edge,ite_true,value,Int.neg_mul,Int.natCast_mul]
  omega

theorem score_lower (a c p q : Nat) :
    value (edge false (p,q)) a c=(p*a:Nat)-((q*c:Nat):Int) := by
  simp only [edge,Bool.false_eq_true,ite_false,value,Int.neg_mul,Int.natCast_mul]
  omega

theorem digits (hb : 1<b) (hn : 0<n) (hp : p<b^n) (hq : q<b^n) :
    2*((p+q)*b^(n-1))<b^(2*n+1) := by
  have small : 2*(p+q)<(b*b)*b^n := by
    have bb := Nat.mul_le_mul (show 2≤b by omega) (show 2≤b by omega)
    have := Nat.mul_le_mul_right (b^n) bb
    omega
  have e := Nat.mul_lt_mul_of_pos_right small (Nat.pow_pos (n:=n-1) (by omega : 0<b))
  rw [Nat.mul_assoc 2, Nat.mul_assoc (b*b),← Nat.pow_add,show b*b=b^2 by
    rw [Nat.pow_succ,Nat.pow_one],← Nat.pow_add,show 2+(n+(n-1))=2*n+1 by omega] at e
  exact e

variable (A : Reader b Q) [DecidableEq Q]

/-- At either optimal slope, lengths n and 5n+1 suffice. -/
def constants (hi : Bool) : Maxima :=
  compute A (edge hi (endpoint A hi)) (2*A.states.length+1)

private theorem wide (hb : 1<b) (read : A.Reads (fun a c => F a=c)) (hi : Bool) :
    let B := budget A (endpoint A hi)
    (B:Int) - (-(B:Int)) < (b^(2*A.states.length+1):Nat) := by
  intro B
  have ⟨a,_,c⟩ := endpoint_size A hb read hi
  have hn : 0<A.states.length := List.length_pos_of_mem (A.complete A.initial)
  have : 2*B<b^(2*A.states.length+1) := digits hb hn a c
  omega

theorem constants_correct (hb : 1<b) (read : A.Reads (fun a c => F a=c)) (hi : Bool) :
    let L := edge hi (endpoint A hi)
    (constants A hi).Valid F L ∧ OnLine b F L (constants A hi).eventual := by
  apply calculate hb read _ _ (wide A hb read hi)
  · intro a
    cases hi
    · rw [score_lower]
      have := (lower A hb read).2.1 a
      omega
    rw [score_upper]
    have := (upper A hb read).2.1 a
    omega
  intro N
  cases hi
  · obtain ⟨a,ha,e⟩ := (lower A hb read).2.2 N
    exact ⟨a,ha,by rw [score_lower];omega⟩
  obtain ⟨a,ha,e⟩ := (upper A hb read).2.2 N
  exact ⟨a,ha,by rw [score_upper];omega⟩

theorem cutoff (hi : Bool) : (constants A hi).cutoff=b^(3*A.states.length+1) := by
  change b^(A.states.length+(2*A.states.length+1))=_
  congr 1
  omega

end IMark.Driven.Joint.Slope
