import IMark.Research.RayStateParity

/-!
# A linear number of codes in (bc)^j for all continuations

Write b = 2^r 3^s c. A full block of width B=b^j uses prime powers
P and Q immediately above B. The product PQ has a divisor (2^r 3^s)^j
already supplied by alignment, so the reduced modulus is at most
6(bc)^j. The two exceptional samples cost a further factor of four.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthParity GrowthWeight Complexity WeightBase

variable {b c x y e i j P Q B D M t : Nat}

def Split (b c : Nat) := ∃ r s, b=2^r*3^s*c

theorem Split.positive (h : Split b c) (hb : 1 < b) : 0 < c := by
  obtain ⟨r,s,e⟩ := h
  by_cases z : c=0
  · rw [z,Nat.mul_zero] at e;omega
  omega

private theorem cop_two (h : ¬2 ∣ x) : Nat.Coprime 2 x := by
  have a := Nat.gcd_dvd_left 2 x
  have a' := Nat.le_of_dvd (by decide : 0 < 2) a
  have l := Nat.gcd_pos_of_pos_left x (by decide : 0 < 2)
  have b := Nat.gcd_dvd_right 2 x
  by_cases eq : Nat.gcd 2 x=2
  · rw [eq] at b;contradiction
  unfold Nat.Coprime;omega

private theorem cop_three (h : ¬3 ∣ x) : Nat.Coprime 3 x := by
  have a := Nat.gcd_dvd_left 3 x
  have a' := Nat.le_of_dvd (by decide : 0 < 3) a
  have l := Nat.gcd_pos_of_pos_left x (by decide : 0 < 3)
  have b := Nat.gcd_dvd_right 3 x
  by_cases eq : Nat.gcd 3 x=3
  · rw [eq] at b;contradiction
  by_cases bad : Nat.gcd 3 x=2
  · rw [bad] at a;omega
  unfold Nat.Coprime;omega

theorem decompose (hb : 0 < b) : ∃ c, Split b c ∧ Admits b c := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases two : 2 ∣ b
    · obtain ⟨m,rfl⟩ := two
      obtain ⟨c,⟨r,s,e⟩,h⟩ := ih m (by omega) (by omega)
      exact ⟨c,⟨r+1,s,by rw [e,Nat.pow_succ'];ac_rfl⟩,
        ⟨Nat.dvd_mul_left_of_dvd h.divides _,h.two,h.three⟩⟩
    by_cases three : 3 ∣ b
    · obtain ⟨m,rfl⟩ := three
      obtain ⟨c,⟨r,s,e⟩,h⟩ := ih m (by omega) (by omega)
      exact ⟨c,⟨r,s+1,by rw [e,Nat.pow_succ'];ac_rfl⟩,
        ⟨Nat.dvd_mul_left_of_dvd h.divides _,h.two,h.three⟩⟩
    exact ⟨b,⟨0,0,by simp⟩,⟨Nat.dvd_refl _,cop_two two,cop_three three⟩⟩

private theorem modulus (h : Split b c) (hb : 1 < b) (j : Nat)
    (lp : b^j ≤ 2^i) (lq : b^j ≤ 3^t) (cap : 2^i*3^t ≤ 6*b^j*b^j) :
    ∃ e, 0 < e ∧ e ≤ 6*(b*c)^j ∧
      ∀ x y, x%e=y%e → (b^j*x)%(2^i*3^t)=(b^j*y)%(2^i*3^t) := by
  have pc := h.positive hb
  obtain ⟨r,s,eq⟩ := h
  let D := 2^(r*j)*3^(s*j)
  have pd : 0 < D := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have pb : b^j=D*c^j := by unfold D;rw [eq,Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul]
  have ld := Nat.le_mul_of_pos_right D (Nat.pow_pos (n := j) pc)
  rw [← pb] at ld
  have left : 2^(r*j) ≤ 2^i := Nat.le_trans (Nat.le_mul_of_pos_right _
    (Nat.pow_pos (by decide : 0 < 3))) (Nat.le_trans ld lp)
  have right : 3^(s*j) ≤ 3^t := Nat.le_trans (Nat.le_mul_of_pos_left _
    (Nat.pow_pos (by decide : 0 < 2))) (Nat.le_trans ld lq)
  have dv : D ∣ 2^i*3^t := Nat.mul_dvd_mul
    (Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp left))
    (Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp right))
  obtain ⟨e,he⟩ := dv
  have pos : 0 < 2^i*3^t := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨e,by rw [he] at pos;exact Nat.pos_of_mul_pos_left pos,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ pd
    rw [← he,Nat.mul_pow]
    have a : D*(6*(b^j*c^j))=6*b^j*b^j := by rw [pb];ac_rfl
    rwa [a]
  intro x y same
  rw [pb,he,Nat.mul_assoc,Nat.mul_assoc D _ y,Nat.mul_mod_mul_left,Nat.mul_mod_mul_left,
    Nat.mul_mod,Nat.mul_mod (c^j) y,same]

def code (B P Q e x : Nat) :=
  x%e + e*(flag P (B*x)+2*flag Q (B*x))

private theorem scale_bound (a : P ≤ 2*B) (d : Q ≤ 3*B) : P*Q ≤ 6*B*B := by
  have eq : 2*B*(3*B)=6*B*B := by rw [show 6=2*3 by decide];ac_rfl
  exact Nat.le_trans (Nat.mul_le_mul a d) (Nat.le_of_eq eq)

theorem codes (h : Split b c) (hb : 1 < b) (j : Nat) :
    ∃ key : Nat → Nat, (∀ n, key n < 24*(b*c)^j) ∧
      ∀ x y, 6*b^j ≤ x → 6*b^j ≤ y → key x=key y → Suffixes b j x y := by
  have pb : 0 < b^j := Nat.pow_pos (by omega)
  obtain ⟨i,lo,hi⟩ := next_power (by decide : 1 < 2) pb
  obtain ⟨t,lo',hi'⟩ := next_power (by decide : 1 < 3) pb
  have bound := scale_bound hi hi'
  obtain ⟨e,pe,le,res⟩ := modulus h hb j (by omega : b^j ≤ 2^i)
    (by omega : b^j ≤ 3^t) bound
  refine ⟨code (b^j) (2^i) (3^t) e,?_,?_⟩
  · intro n
    have lt := pair_lt (Nat.mod_lt n pe)
      (pair_lt (flag_lt (2^i) (b^j*n)) (flag_lt (3^t) (b^j*n)))
    unfold code
    omega
  intro x y px py eq
  obtain ⟨r,z⟩ := pair_unique (Nat.mod_lt x pe) (Nat.mod_lt y pe) eq
  obtain ⟨p,q⟩ := pair_unique (flag_lt _ _) (flag_lt _ _) z
  have same := res x y r
  apply pad hb (by omega) (by omega)
  intro a small
  by_cases two : 2^i ∣ b^j*x+a
  · exact sample (Nat.dvd_mul_right _ _) same p (by omega) two
  by_cases three : 3^t ∣ b^j*x+a
  · exact sample (Nat.dvd_mul_left _ _) same q (by omega) three
  have left := Nat.mul_le_mul_right (b^j) px
  have right := Nat.mul_le_mul_right (b^j) py
  rw [Nat.mul_comm x] at left
  rw [Nat.mul_comm y] at right
  apply stable (by omega) (by omega) _ two three
  rw [Nat.add_mod,Nat.add_mod (b^j*y),same]

end IMark.Long.OffsetGrid.StateCost
