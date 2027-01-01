import IMark.Research.OddOrderCover

/-!
# Removing a common factor coprime to six

The actual values on multiples of d are those of the smaller game.
At odd multiples of three, the two half arguments and the third
are all exact. Thus a reset in the scaled progression occurs at
exactly the same index as in the primitive one.
-/

namespace IMark.Long.OddOrder

variable {A x y j d n : Nat}

theorem scale_zero (unit : Nat.gcd d 6=1) :
    Z A (d*x) (d*y) (d*n) ↔ Z A x y n := by
  unfold Z
  rw [Nat.mul_left_comm A d x,Nat.mul_left_comm A d y,Nat.mul_left_comm A d n,
    Scaling.value_scale unit]

theorem scale_reset (g : Pair A x y j) (unit : Nat.gcd d 6=1) (row : n%6=3) :
    Reset A (d*x) (d*y) (d*n) ↔ Reset A x y n := by
  have := g.facts
  have ex : 2 ∣ n-x := by omega
  have ey : 2 ∣ n-y := by omega
  have en : 3 ∣ n := by omega
  unfold Reset Jump
  rw [← Nat.mul_sub_left_distrib,← Nat.mul_sub_left_distrib,
    Nat.mul_div_assoc _ ex,Nat.mul_div_assoc _ ey,Nat.mul_div_assoc _ en,
    scale_zero unit,scale_zero unit,scale_zero unit]

theorem descend (g : Pair A x y j) (unit : Nat.gcd d 6=1)
    (h : Bounded A (d*x) (d*y)) : Bounded A x y := by
  have odd : d%2=1 := by
    have no : ¬2 ∣ d := by
      intro e
      have z := Nat.dvd_gcd e (by decide : 2 ∣ 6)
      rw [unit] at z
      omega
    omega
  obtain ⟨K,h⟩ := h
  refine ⟨K,?_⟩
  intro r row
  have t : (d*r)%6=3 := by
    rw [Nat.mul_mod,row]
    rcases (show d%6=1 ∨ d%6=3 ∨ d%6=5 by omega) with e|e|e <;> rw [e] <;> decide
  obtain ⟨i,hi,z⟩ := h _ t
  have := g.progress i
  rw [← Nat.mul_add,Nat.mul_left_comm i d,← Nat.mul_add,scale_reset g unit (by omega)] at z
  exact ⟨i,hi,z⟩

private theorem split (g : Pair A x y j) (nine : ¬9 ∣ x+y) :
    ∃ d p q, Nat.gcd d 6=1 ∧ Pair A p q j ∧ Nat.Coprime p q ∧ ¬9 ∣ p+q ∧
      x=d*p ∧ y=d*q := by
  let d := Nat.gcd x y
  let p := x/d
  let q := y/d
  have pos : 0<d := Nat.gcd_pos_of_pos_left y g.pos
  have ex : d*p=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have ey : d*q=y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have sum : d*(p+q)=x+y := by rw [Nat.mul_add,ex,ey]
  have cop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd pos
  have d2 : ¬2 ∣ d := fun h => by
    have h' := Nat.dvd_mul_right_of_dvd h p
    have := g.odd
    omega
  have d3 : ¬3 ∣ d := fun h => g.unit (by rw [← ex];exact Nat.dvd_mul_right_of_dvd h p)
  have unit : Nat.gcd d 6=1 := by
    rw [Nat.gcd_comm,Nat.gcd_rec]
    rcases (show d%6=1 ∨ d%6=5 by omega) with e|e <;> rw [e] <;> decide
  have c2 : Nat.Coprime 2 d := by unfold Nat.Coprime; rw [Nat.gcd_rec,show d%2=1 by omega];decide
  have c3 : Nat.Coprime 3 d :=
    Nat.Coprime.coprime_dvd_left (by decide : 3 ∣ 6)
      (show Nat.Coprime 6 d by unfold Nat.Coprime; rw [Nat.gcd_comm];exact unit)
  have pn : 0<p := Nat.pos_of_mul_pos_left (by rw [ex]; exact g.pos : 0<d*p)
  have pq : p<q := Nat.lt_of_mul_lt_mul_left (by rw [ex,ey];exact g.lt : d*p<d*q)
  have po : p%2=1 := by
    have e : ¬2 ∣ p := fun h => by
      have := Nat.dvd_mul_left_of_dvd h d
      have := g.odd
      omega
    omega
  have eq : q%4=p%4 := Bound.cancel (a:=0) (show Nat.Coprime 4 d from c2.pow_left 2)
    (by rw [Nat.add_zero,Nat.add_zero,ex,ey];exact g.equal)
  have pu : ¬3 ∣ p := fun h => g.unit (by rw [←ex];exact Nat.dvd_mul_left_of_dvd h d)
  have ps : 3 ∣ p+q := c3.dvd_of_dvd_mul_left (by rw [sum];exact g.opposite)
  have n : ¬9 ∣ p+q := fun h => nine (by rw [←sum];exact Nat.dvd_mul_left_of_dvd h d)
  exact ⟨d,p,q,unit,⟨g.power,g.even,pn,pq,po,eq,pu,ps⟩,cop,n,ex.symm,ey.symm⟩

theorem Pair.unbounded_all (g : Pair A x y j) (nine : ¬9 ∣ x+y) : ¬Bounded A x y := by
  obtain ⟨d,p,q,unit,h,cop,n,ex,ey⟩ := split g nine
  rw [ex,ey]
  exact fun cap => h.unbounded n cop (descend h unit cap)

theorem Pair.obstruction (g : Pair A x y j) (nine : ¬9 ∣ x+y) :
    ¬Uniform (A*x) (A*y) ∧ ¬∃ c, PaperBound (A*x) (A*y) c :=
  ⟨fun u => g.unbounded_all nine (g.uniform_iff.mp u),
    fun h => g.unbounded_all nine (g.full_needs.2 h)⟩

end IMark.Long.OddOrder
