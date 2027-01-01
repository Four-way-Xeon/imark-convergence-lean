import IMark.Research.PhaseScale

/-!
# Hitting any digit prefix with bounded powers of two and three

For a prescribed prefix p in any integer base b, a fixed finite
rectangle of smooth multiples of x hits a cylinder beginning with p.
The rectangle can be chosen independently of x. The length of the
remaining suffix may be required to exceed any given threshold by
taking x sufficiently large. Only natural-number arithmetic is used.
-/

namespace IMark.Long.SmoothPrefix

variable {a b p q x y : Nat}

/-- The first power at which p*b^k reaches x. -/
private theorem cross (hb : 1 < b) (hp : 0 < p) (le : p ≤ x) :
    ∃ k, x ≤ p*b^k ∧ p*b^k < b*x := by
  have top : x ≤ p*b^x :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hb)) (Nat.le_mul_of_pos_left _ hp)
  suffices go : ∀ k, x ≤ p*b^k → ∃ i, x ≤ p*b^i ∧ p*b^i < b*x from go x top
  intro k
  induction k with
  | zero =>
    intro h
    refine ⟨0,h,?_⟩
    simpa only [Nat.pow_zero,Nat.mul_one, Nat.one_mul] using
      Nat.lt_of_le_of_lt le (show x < b*x by
        simpa using Nat.mul_lt_mul_of_pos_right hb (Nat.lt_of_lt_of_le hp le))
  | succ k ih =>
    intro hi
    by_cases low : x ≤ p*b^k
    · exact ih low
    refine ⟨k+1,hi,?_⟩
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm b x]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- Interpolate from a^q to b^q by replacing one factor at a time. -/
private theorem bridge (ha : 0 < a) (lt : a < b)
    (close : p*b < (p+1)*a) (hx : 0 < x)
    (lo : a^q*x ≤ y) (hi : y ≤ b^q*x) :
    ∃ i j, i ≤ q ∧ j ≤ q ∧ y ≤ a^i*b^j*x ∧ p*(a^i*b^j*x) < (p+1)*y := by
  induction q generalizing x with
  | zero =>
    refine ⟨0,0,by omega,by omega,?_,?_⟩
    · simpa using hi
    · simp only [Nat.pow_zero,Nat.one_mul] at lo hi ⊢
      rw [show y = x by omega,Nat.succ_mul p]
      omega
  | succ q ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at lo hi
    have hb : 0 < b := by omega
    by_cases small : y ≤ a^q*(b*x)
    · refine ⟨q,1,by omega,by omega,by rwa [Nat.pow_one,Nat.mul_assoc],?_⟩
      calc
        _ = p*b*(a^q*x) := by rw [Nat.pow_one]; ac_rfl
        _ < (p+1)*a*(a^q*x) :=
          Nat.mul_lt_mul_of_pos_right close (Nat.mul_pos (Nat.pow_pos ha) hx)
        _ = (p+1)*(a^q*(a*x)) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ lo
    · obtain ⟨i,j,ii,jj,l,h⟩ := ih (Nat.mul_pos hb hx) (Nat.le_of_not_ge small) hi
      refine ⟨i,j+1,by omega,by omega,?_,?_⟩
      all_goals rw [Nat.pow_succ,← Nat.mul_assoc (a^i),Nat.mul_assoc (a^i*b^j)]
      · exact l
      · exact h

/-- The common exponent bound does not depend on the starting heap. -/
theorem cover (hb : 1 < b) (hp : 0 < p) :
    ∃ D, ∀ x, p ≤ x → ∃ i j k, i ≤ D ∧ j ≤ D ∧
      p*b^k ≤ 2^i*3^j*x ∧ 2^i*3^j*x < (p+1)*b^k := by
  obtain ⟨s,t,⟨a,c,ea⟩,⟨d,e,ed⟩,lt,ratio,_⟩ := PhaseScale.close p hp
  have pos : 0 < s := by rw [ea]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  obtain ⟨r,_,big,_⟩ := PhaseScale.overtakes pos lt
  let q := (r+1)*b
  have bound : b*s^q ≤ t^q := by
    have grow := Nat.pow_le_pow_left big b
    rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at grow
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2)))) grow
  refine ⟨2*(a*q+d*q)+(c*q+e*q),?_⟩
  intro x hx
  have low : x ≤ s^q*x := Nat.le_mul_of_pos_left _ (Nat.pow_pos pos)
  obtain ⟨k,lo,hi⟩ := cross hb hp (Nat.le_trans hx low)
  have up : p*b^k ≤ t^q*x := by
    rw [← Nat.mul_assoc] at hi
    exact Nat.le_trans (Nat.le_of_lt hi) (Nat.mul_le_mul_right _ bound)
  obtain ⟨i,j,ii,jj,l,h⟩ := bridge pos lt ratio (by omega : 0 < x) lo up
  have convert : s^i*t^j = 2^(2*(a*i+d*j))*3^(c*i+e*j) := by
    rw [ea,ed,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul,
      ← Nat.pow_mul,← Nat.pow_mul,Nat.pow_mul 2,show 2^2 = 4 by decide,Nat.pow_add,Nat.pow_add]
    ac_rfl
  have h₁ := Nat.mul_le_mul_left a ii
  have h₂ := Nat.mul_le_mul_left d jj
  have h₃ := Nat.mul_le_mul_left c ii
  have h₄ := Nat.mul_le_mul_left e jj
  refine ⟨2*(a*i+d*j),c*i+e*j,k,by omega,by omega,by rwa [← convert],?_⟩
  rw [← convert]
  apply (Nat.mul_lt_mul_left hp).mp
  rw [Nat.mul_left_comm p (p+1)]
  exact h

end IMark.Long.SmoothPrefix
