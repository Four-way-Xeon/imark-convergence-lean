import IMark.Research.Edge23Tower
import IMark.Research.Multiples

/-!
# A forward test for exact growth of the projection weight

Suppose 2^(i+1) and 3^(j+1) both fail to divide n. If the weight
at n−5 plus two exceeds 37·2^i·3^j then n and every exact quotient by
a product of twos and threes must be winning. Thus the next weight
increases by exactly one. No knowledge of the outcome at n is needed.

A different bound on a drop uses only the ternary divisibility of n
and the new weight. For a large relative drop the exact zero giving
that drop has its own pair of left neighbours on many ternary levels.
-/

namespace IMark.Long.Edge23

open OffsetGrid Multiples

variable {n m a b i j k : Nat}

private theorem div_power {v x h : Nat} (lo : h ∣ x) : v*h ∣ v*x :=
  Nat.mul_dvd_mul (Nat.dvd_refl _) lo

private theorem exponent {v x : Nat} (h : ¬v^(i+1) ∣ v^a*x) : a ≤ i := by
  apply Nat.le_of_not_gt
  intro gt
  exact h (Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow _ gt) _)

private theorem reserve (off : ¬3^(j+1) ∣ n) (e : n = 2^a*(3^b*m)) :
    b ≤ j ∧ ¬3^(j-b+1) ∣ m := by
  have h : ¬3^(j+1) ∣ 3^b*m := fun x => off (by rw [e];exact Nat.dvd_mul_left_of_dvd x _)
  have le := exponent h
  refine ⟨le,fun z => h ?_⟩
  rw [show j+1 = b+(j-b+1) by omega,Nat.pow_add]
  exact div_power z

/-- The factor of four forced in the high case pays for the
difference between the constants 37 and 75. -/
theorem marked_le (two : ¬2^(i+1) ∣ n) (three : ¬3^(j+1) ∣ n)
    (h : Marked 2 3 n) : W n+2 ≤ 37*(2^i*3^j) := by
  obtain ⟨a,b,m,e,z⟩ := h
  obtain ⟨lb,cap⟩ := reserve three e
  have no : ¬2^(i+1) ∣ 2^a*(3^b*m) := e ▸ two
  have la := exponent no
  rw [e]
  apply Nat.le_trans (smooth_le m a b)
  by_cases big : 36 ≤ W m
  · have room : a+2 ≤ i := by
      apply Nat.le_of_not_gt
      intro lt
      apply no
      have dv : 2^(a+2) ∣ 2^a*(3^b*m) := by
        rw [Nat.pow_add]
        exact div_power (Nat.dvd_mul_left_of_dvd
          (Nat.dvd_trans (by decide : 2^2 ∣ 12) (multiple big z)) _)
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ lt) dv
    have budget := Nat.mul_le_mul_left (2^a) (Nat.mul_le_mul_left (3^b) (limit z cap))
    rw [Nat.mul_left_comm (3^b) 75,← Nat.pow_add,Nat.add_sub_of_le lb,
      Nat.mul_left_comm (2^a) 75] at budget
    have more := Nat.mul_le_mul_right (3^j) (Nat.pow_le_pow_right (by decide : 0 < 2) room)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_right_comm _ 2 (3^j),Nat.mul_right_comm _ 2 (3^j)] at more
    omega
  have estimate := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide : 0 < 2) la)
    (Nat.pow_le_pow_right (by decide : 0 < 3) lb)
  rw [← Nat.mul_assoc, Nat.mul_comm _ (W m+2)]
  exact Nat.mul_le_mul (by omega) estimate

/-- A purely arithmetic test made before reading the new outcome. -/
theorem forward (two : ¬2^(i+1) ∣ n) (three : ¬3^(j+1) ∣ n)
    (hw : 37*(2^i*3^j) < W n+2) :
    ¬ Marked 2 3 n ∧ weight 2 3 n = W n+1 := by
  have miss := fun h => Nat.not_lt_of_ge (marked_le two three h) hw
  have sz := Nat.mul_pos (Nat.pow_pos (n := i) (by decide : 0 < 2))
    (Nat.pow_pos (n := j) (by decide : 0 < 3))
  have big := large (n := n) (by omega)
  exact ⟨miss,rise_eq (by decide) (by decide) rfl (by omega) miss⟩

/-- An entry causing less than unit growth. The new weight has no
additive shift from the cost of the marked quotient m. -/
structure Entry (n a b m : Nat) : Prop where
  atPoint : n = 2^a*(3^b*m)
  zero : Z m
  cost : 2*weight 2 3 n+2 = 2^a+2^a*3^b

theorem entry (hn : 5 ≤ n) (drop : weight 2 3 n ≤ W n) :
    ∃ a b m, Entry n a b m := by
  obtain ⟨a,b,m,e,z,c⟩ := jump (u := 2) (v := 3) hn (Nat.lt_succ_of_le drop)
  exact ⟨a,b,m,e,z,c⟩

theorem Entry.relative (e : Entry n a b m) (off : ¬3^(j+1) ∣ n) :
    W n+2 ≤ 150*(3^(j-b)*(weight 2 3 n+1)) := by
  obtain ⟨_,cap⟩ := reserve off e.atPoint
  have up := smooth_le m a b
  rw [← e.atPoint] at up
  have scale : 2^a*3^b ≤ 2*(weight 2 3 n+1) := by
    rw [Nat.mul_add,Nat.mul_one,e.cost]
    exact Nat.le_add_left _ _
  rw [← Nat.mul_assoc] at up
  apply Nat.le_trans up
  apply Nat.le_trans (Nat.mul_le_mul scale (limit e.zero cap))
  exact Nat.le_of_eq (by
    rw [show (150 : Nat) = 2*75 by decide]
    ac_rfl)

/-- The old weight cannot exceed this multiple of the new one,
regardless of how many times n is divisible by two. -/
theorem relative (hn : 5 ≤ n) (off : ¬3^(j+1) ∣ n) :
    W n+2 ≤ 150*(3^j*(weight 2 3 n+1)) := by
  by_cases drop : weight 2 3 n ≤ W n
  · obtain ⟨a,b,m,e⟩ := entry hn drop
    exact Nat.le_trans (e.relative off)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))))
  have := Nat.le_mul_of_pos_left (weight 2 3 n+1) (Nat.pow_pos (n := j) (by decide : 0 < 3))
  omega

/-- A large relative drop at n enforces a whole tower at every
exact losing ancestor attaining its new weight. -/
theorem Entry.tower (e : Entry n a b m) (ratio : 150*(3^k*(weight 2 3 n+1)) < W n+2) :
    4*3^(k+1) ∣ m ∧ Pair (m/3^(k+1)) := by
  apply Edge23.tower e.zero
  apply Nat.le_of_not_gt
  intro small
  have low : W m+2 ≤ 75*3^k := by
    have := Nat.pow_pos (n := k) (by decide : 0 < 3)
    omega
  have up := smooth_le m a b
  rw [← e.atPoint,← Nat.mul_assoc] at up
  have scale : 2^a*3^b ≤ 2*(weight 2 3 n+1) := by
    rw [Nat.mul_add,Nat.mul_one,e.cost]
    exact Nat.le_add_left _ _
  apply Nat.not_lt_of_ge _ ratio
  exact Nat.le_trans up (Nat.le_trans (Nat.mul_le_mul scale low)
    (Nat.le_of_eq (by rw [show (150 : Nat) = 2*75 by decide];ac_rfl)))

end IMark.Long.Edge23
