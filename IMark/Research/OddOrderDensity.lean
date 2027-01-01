import IMark.Research.OddOrderDensityLower

/-!
# Exact proportions at equal positive orders of three

Relative to all pairs 0 < u < v < N the equal positive orders have
proportion 1/18. Their uniform and nonuniform portions contribute
1/270 and 7/135 respectively. Each limit is expressed by sharp lower
bounds for both the set and its complement, using rational tests.
-/

namespace IMark.Long.OddOrder.Density
open ParameterTiles

variable {P Q R : Nat → Nat → Prop} {a b d : Nat}

/-- Lower bounds on both a set and its complement pin down its proportion. -/
def Proportion (P : Nat → Nat → Prop) (a d : Nat) : Prop :=
  Lower P a d ∧ Lower (fun u v => ¬P u v) (d-a) d

/-- Add proportions of disjoint witnesses with a common denominator. -/
theorem combine (ha : 0<a) (hb : 0<b) (p : Lower P a d) (q : Lower Q b d)
    (apart : ∀ u v, P u v → Q u v → False)
    (left : ∀ u v, P u v → R u v) (right : ∀ u v, Q u v → R u v) :
    Lower R (a+b) d := by
  intro r s lt
  have l := Nat.mul_lt_mul_of_pos_right lt ha
  have h := Nat.mul_lt_mul_of_pos_right lt hb
  rw [Nat.mul_right_comm r] at l h
  obtain ⟨M,f⟩ := p _ _ l
  obtain ⟨K,g⟩ := q _ _ h
  refine ⟨M+K,?_⟩
  intro N hn
  obtain ⟨ps,np,lp,vp⟩ := f N (by omega)
  obtain ⟨qs,nq,lq,vq⟩ := g N (by omega)
  refine ⟨ps ++ qs,List.nodup_append.mpr ⟨np,nq,?_⟩,?_,?_⟩
  · intro x hx y hy eq
    subst y
    exact apart _ _ (vp _ hx).2.2.2 (vq _ hy).2.2.2
  · have t := Nat.add_lt_add lp lq
    rw [← Nat.add_mul,← Nat.mul_add,← Nat.mul_add,← Nat.mul_add,
      Nat.mul_comm r, Nat.mul_comm s, Nat.mul_assoc, Nat.mul_assoc] at t
    rw [List.length_append]
    exact Nat.lt_of_mul_lt_mul_left t
  intro x hx
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨i,j,k,y⟩ := vp _ h
    exact ⟨i,j,k,left _ _ y⟩
  obtain ⟨i,j,k,y⟩ := vq _ h
  exact ⟨i,j,k,right _ _ y⟩

private theorem noncommon {u v : Nat} (h : Outside u v) : ¬Same u v := by
  rintro ⟨k,hk,a,b⟩
  have d : 3 ∣ 3^k := Nat.dvd_trans (by decide : 3 ∣ 3^1) (Nat.pow_dvd_pow _ hk)
  exact h ⟨Nat.dvd_trans d a.1,Nat.dvd_trans d b.1⟩

theorem rest : Lower (fun u v => ¬Same u v) 255 270 :=
  combine (by decide) (by decide) outside mixed
    (fun _ _ h a => h (common a)) (fun _ _ => noncommon) (fun _ _ => assigned_mixed)

theorem same : Proportion Same 15 270 :=
  ⟨combine (by decide) (by decide) positive negative
    (fun _ _ p q => q.2 p.2) (fun _ _ p => p.1) (fun _ _ q => q.1),rest⟩

theorem pass : Proportion Pass 1 270 :=
  ⟨positive,combine (by decide) (by decide) rest negative
    (fun _ _ p q => p q.1) (fun _ _ p q => p q.1) (fun _ _ p q => p.2 q.2)⟩

theorem fail : Proportion Fail 14 270 :=
  ⟨negative,combine (by decide) (by decide) rest positive
    (fun _ _ p q => p q.1) (fun _ _ p q => p q.1) (fun _ _ p q => q.2 p.2)⟩

theorem proportions :
    Proportion Same 1 18 ∧ Proportion Pass 1 270 ∧ Proportion Fail 7 135 := by
  refine ⟨⟨?_,?_⟩,pass,⟨?_,?_⟩⟩
  · intro r s lt
    exact same.1 r s (by omega)
  · intro r s lt
    exact same.2 r s (by omega)
  · intro r s lt
    exact fail.1 r s (by omega)
  · intro r s lt
    exact fail.2 r s (by omega)

end IMark.Long.OddOrder.Density
