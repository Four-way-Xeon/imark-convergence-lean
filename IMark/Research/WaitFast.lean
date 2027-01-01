import IMark.Research.WaitBisect
import IMark.Research.WaitSlopeRecover

/-!
# Exact rates and optimal additive constants from state tables

Binary search isolates the rational rate. Reducing the fraction keeps
the same error budget valid, so the cutoff and two finite maximum
calculations need no additional digits.
-/

namespace IMark.Driven.Joint.Slope

open Height

variable {b : Nat} {Q : Type} {F : Nat → Nat}
  {p q r s x y B : Nat}

private theorem same_top (pos : 0<q) (le : s≤q) (eq : r*q=p*s)
    (old : q*y≤p*x+B) : s*y≤r*x+B := by
  have h := Nat.mul_le_mul_left s old
  rw [Nat.mul_add,Nat.mul_left_comm s q,← Nat.mul_assoc s p,Nat.mul_comm s p,
    ← eq,Nat.mul_assoc r q,Nat.mul_left_comm r q] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right B le
  omega

private theorem same_bottom (pos : 0<q) (le : s≤q) (eq : r*q=p*s)
    (old : p*x≤q*y+B) : r*x≤s*y+B := by
  have h := Nat.mul_le_mul_left s old
  rw [Nat.mul_add,Nat.mul_left_comm s q,← Nat.mul_assoc s p,Nat.mul_comm s p,
    ← eq,Nat.mul_assoc r q,Nat.mul_left_comm r q] at h
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [Nat.mul_add]
  have := Nat.mul_le_mul_right B le
  omega

variable (A : Reader b Q) [DecidableEq Q]

/-- The evaluated expression uses only the polynomial comparison test
and rational reconstruction. The exhaustive endpoint is used in proofs. -/
def fast (hi : Bool) : Rate :=
  recover (left A hi) (precision A) (b^A.states.length-1)

theorem fast_spec (hb : 1<b) (read : A.Reads (fun a c => F a=c)) (hi : Bool) :
    let s := fast A hi
    let r := endpoint A hi
    0<s.2 ∧ s.2≤r.2 ∧ s.1≤r.1 ∧ s.1*r.2=r.1*s.2 ∧ Nat.Coprime s.1 s.2 := by
  have ⟨_,pos,small⟩ := endpoint_size A hb read hi
  have ⟨l,h⟩ := left_spec A hb read hi
  have fine := gap A hb
  have le : (endpoint A hi).2≤b^A.states.length-1 := by omega
  obtain ⟨a,c,d,e⟩ := recover_correct fine pos le l h
  exact ⟨a,c,d,e,recover_coprime (by omega) pos le l h⟩

theorem fast_upper (hb : 1<b) (read : A.Reads (fun a c => F a=c)) :
    Upper F (fast A true).1 (fast A true).2 (budget A (endpoint A true)) := by
  have h := upper A hb read
  obtain ⟨pos,le,_,eq,_⟩ := fast_spec A hb read true
  refine ⟨pos,fun a => same_top h.1 le eq (h.2.1 a),?_⟩
  intro N
  obtain ⟨a,ha,hit⟩ := h.2.2 N
  exact ⟨a,ha,same_bottom h.1 le eq hit⟩

theorem fast_lower (hb : 1<b) (read : A.Reads (fun a c => F a=c)) :
    Lower F (fast A false).1 (fast A false).2 (budget A (endpoint A false)) := by
  have h := lower A hb read
  obtain ⟨pos,le,_,eq,_⟩ := fast_spec A hb read false
  refine ⟨pos,fun a => same_bottom h.1 le eq (h.2.1 a),?_⟩
  intro N
  obtain ⟨a,ha,hit⟩ := h.2.2 N
  exact ⟨a,ha,same_top h.1 le eq hit⟩

def fastConstants (hi : Bool) :=
  compute A (edge hi (fast A hi)) (2*A.states.length+1)

theorem fast_exact (hb : 1<b) (read : A.Reads (fun a c => F a=c)) (hi : Bool) :
    let L := edge hi (fast A hi)
    (fastConstants A hi).Valid F L ∧ OnLine b F L (fastConstants A hi).eventual := by
  let B := budget A (endpoint A hi)
  have ⟨p,_,q⟩ := endpoint_size A hb read hi
  have width : 2*B<b^(2*A.states.length+1) := digits hb
    (List.length_pos_of_mem (A.complete A.initial)) p q
  apply calculate (B:=(B:Int)) (D:=-(B:Int)) hb read _ _ (by omega)
  · intro a
    cases hi
    · have h := (fast_lower A hb read).2.1 a
      rw [score_lower]
      unfold B
      omega
    have h := (fast_upper A hb read).2.1 a
    rw [score_upper]
    unfold B
    omega
  intro N
  cases hi
  · obtain ⟨a,ha,e⟩ := (fast_lower A hb read).2.2 N
    exact ⟨a,ha,by rw [score_lower];unfold B;omega⟩
  obtain ⟨a,ha,e⟩ := (fast_upper A hb read).2.2 N
  exact ⟨a,ha,by rw [score_upper];unfold B;omega⟩

theorem fast_cutoff (hi : Bool) :
    (fastConstants A hi).cutoff=b^(3*A.states.length+1) := cutoff A hi

end IMark.Driven.Joint.Slope
