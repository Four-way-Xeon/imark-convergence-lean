import IMark.Research.WaitCross

/-!
# The entire interval of attainable ratios

A least waiting time can fall by at most one per start. Under any
sharp affine upper and lower envelopes this identifies every
rational subsequential limit, even when no input machine is given.
-/

namespace IMark.Driven.Joint

variable {F : Nat → Nat} {p q r s t v B C D : Nat}

private theorem force {x y K D : Nat}
    (atAll : ∀ k A, ∃ a, A≤a ∧ k*(x*a)≤k*(y*a)+K*a+k*D) : x≤y := by
  obtain ⟨a,ha,score⟩ := atAll (K+1) ((K+1)*D+1)
  by_cases bad : y<x
  · have e := Nat.mul_le_mul_left (K+1) (Nat.mul_le_mul_right a bad)
    rw [Nat.succ_mul y,Nat.mul_add,Nat.succ_mul K a] at e
    omega
  omega

theorem LimitRatio.le (h : LimitRatio F t v) (bound : ∀ a, s*F a≤r*a+C) :
    t*s≤r*v := by
  apply force (K:=s) (D:=v*C)
  intro k A
  obtain ⟨a,ha,_,z⟩ := h.2 k A
  have m := Nat.mul_le_mul_left s z
  have f := Nat.mul_le_mul_left k (Nat.mul_le_mul_left v (bound a))
  rw [Nat.mul_add, Nat.mul_left_comm s k, Nat.mul_left_comm s k,
    Nat.mul_left_comm s t, Nat.mul_left_comm s v] at m
  rw [Nat.mul_add v, Nat.mul_add k, Nat.mul_left_comm v r] at f
  refine ⟨a,ha,?_⟩
  rw [Nat.mul_assoc t s, Nat.mul_assoc r v]
  omega

theorem LimitRatio.ge (h : LimitRatio F t v) (base : ∀ a, p*a≤q*F a+B) :
    p*v≤t*q := by
  apply force (K:=q) (D:=v*B)
  intro k A
  obtain ⟨a,ha,z,_⟩ := h.2 k A
  have m := Nat.mul_le_mul_left q z
  have f := Nat.mul_le_mul_left k (Nat.mul_le_mul_left v (base a))
  rw [Nat.mul_add, Nat.mul_left_comm q k, Nat.mul_left_comm q k,
    Nat.mul_left_comm q t, Nat.mul_left_comm q v] at m
  rw [Nat.mul_add v, Nat.mul_add k, Nat.mul_left_comm v p] at f
  refine ⟨a,ha,?_⟩
  rw [Nat.mul_assoc p v, Nat.mul_assoc t q]
  omega

theorem Hits.change (h : Hits F p q B) (pos : 0<q) (e : p*v=t*q) :
    Hits F t v (v*B) := by
  intro A
  obtain ⟨a,le,l,r⟩ := h A
  have x := Nat.mul_le_mul_left v l
  have y := Nat.mul_le_mul_left v r
  rw [Nat.mul_add, Nat.mul_left_comm v q, Nat.mul_left_comm v p,← Nat.mul_assoc p v,
    e, Nat.mul_assoc t q, Nat.mul_left_comm t q] at x y
  have z := Nat.le_mul_of_pos_left (v*B) pos
  refine ⟨a,le,(Nat.mul_le_mul_left_iff pos).mp ?_,(Nat.mul_le_mul_left_iff pos).mp ?_⟩ <;>
    rw [Nat.mul_add] <;> omega

theorem Lower.hits (h : Lower F p q B) : Hits F p q B := by
  intro A
  obtain ⟨a,l,e⟩ := h.2.2 A
  exact ⟨a,l,e,h.2.1 a⟩

theorem Upper.hits (h : Upper F p q B) : Hits F p q B := by
  intro A
  obtain ⟨a,l,e⟩ := h.2.2 A
  exact ⟨a,l,h.2.1 a,e⟩

/-- Every rational in the closed interval has arbitrarily late hits
in a *fixed* integer strip, including the two endpoints. -/
theorem interval_hits (drop : ∀ a, F a≤F (a+1)+1)
    (l : Lower F p q B) (h : Upper F r s C)
    (left : p*v≤t*q) (right : t*s≤r*v) :
    Hits F t v (t+v+v*B+v*C) := by
  intro A
  by_cases eq : p*v=t*q
  · obtain ⟨a,m,x,y⟩ := l.hits.change l.1 eq A
    exact ⟨a,m,by omega,by omega⟩
  by_cases top : t*s=r*v
  · obtain ⟨a,m,x,y⟩ := h.hits.change h.1 top.symm A
    exact ⟨a,m,by omega,by omega⟩
  obtain ⟨a,m,x,y⟩ := between drop l h (by omega : p*v<t*q) (by omega : t*s<r*v) A
  exact ⟨a,m,by omega,by omega⟩

theorem interval (drop : ∀ a, F a≤F (a+1)+1)
    (l : Lower F p q B) (h : Upper F r s C) (t v : Nat) :
    LimitRatio F t v ↔ 0<v ∧ p*v≤t*q ∧ t*s≤r*v :=
  ⟨fun lim => ⟨lim.1,lim.ge l.2.1,lim.le h.2.1⟩,
    fun z => (interval_hits drop l h z.2.1 z.2.2).limit z.1⟩

theorem bounded_iff (h : Upper F r s C) : (∃ m, ∀ a, F a≤m) ↔ r=0 := by
  constructor
  · rintro ⟨m,cap⟩
    have := h.minimal (s:=1) (r:=0) (C:=m) (by simpa using cap)
    omega
  intro zero
  refine ⟨C,fun a => ?_⟩
  have e := h.2.1 a
  rw [zero,Nat.zero_mul] at e
  have := Nat.le_mul_of_pos_left (F a) h.1
  omega

end IMark.Driven.Joint
