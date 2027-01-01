import IMark.Research.Edge14Source

/-!
# Exact alternation at a dyadic multiple of an active row

For an active row m congruent to 2 modulo 4, the next price
at n = 2^a m is either 2^a or 2^(a+1), provided the old weight
is large relative to 2^a. Exclusion of adjacent active rows
makes the alternatives equivalent to the outcome at m. Under
a higher weight hypothesis the prices alternate down exact thirds.
-/

namespace IMark.Long.Edge14

open OffsetGrid Multiples

variable {n m x a c d j k : Nat}

private theorem price_upper (p : Signal m) (h : 124 ≤ W m) (a : Nat) :
    Q (2^a*m) ≤ 2^(a+1) := by
  unfold Q
  rw [Nat.pow_succ]
  by_cases z : Z m
  · have u := entry_bound z a 0
    rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at u
    omega
  have z' : Z (m/3) := Classical.byContradiction fun no => z ((p.flip h).mpr no)
  have u := entry_bound z' a 1
  rw [Nat.pow_one,Nat.mul_div_cancel' (p.third h).1] at u
  omega

/-- An earlier dyadic prefix would have to stop on the immediately
adjacent row, which cannot carry a second signal. -/
theorem Entry.prefix_length (e : Entry (2^a*m) c d x) (s : Steep (2^a*m))
    (r : m%4=2) (p : Signal m) (h : 124 ≤ W m) : a ≤ c := by
  apply Nat.le_of_not_gt
  intro lt
  have cap := (e.location (k := 0) (by simpa [Steep] using s)).2
  have bound : a ≤ c+1 := by
    apply Nat.le_of_not_gt
    intro gt
    have dv : 2^(a+1) ∣ 2^a*m := by
      rw [Nat.pow_succ]
      exact Nat.mul_dvd_mul_left _ (by omega : 2 ∣ m)
    exact cap (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : c+3 ≤ a+1)) dv)
  have orig := e.atPoint
  have up := price_upper p h a
  have price := e.price
  have eq : a=c+1 := by omega
  subst a
  rw [Nat.pow_succ,Nat.mul_assoc] at orig
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) orig
  obtain ⟨q,high⟩ := e.signal s
  have le : d ≤ 1 := by
    apply Nat.le_of_not_gt
    intro bad
    have huge := Nat.mul_le_mul_left (2^c) (Nat.add_le_add_left
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ d by omega)) 1)
    rw [show 2^(c+1+1)=4*2^c by rw [Nat.pow_succ,Nat.pow_succ];omega] at up
    have := Nat.pow_pos (n := c) (by decide : 0 < 2)
    omega
  rcases (by omega : d=0 ∨ d=1) with rfl|rfl
  · rw [Nat.pow_zero,Nat.one_mul] at same
    rw [← same] at q high
    exact q.separate high p
  rw [Nat.pow_one] at same
  rw [show x = 2*(m/3) by omega] at q high
  exact q.separate high (p.third h).2

private theorem high_row (hw : 500*2^a < W (2^a*m)+2) : 124 ≤ W m := by
  have up := smooth_le m a 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul] at up
  rw [Nat.mul_comm] at hw
  have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hw up)
  omega

theorem read (r : m%4=2) (p : Signal m) (hw : 500*2^a < W (2^a*m)+2) :
    (Q (2^a*m)=2^a ∧ Z m) ∨ (Q (2^a*m)=2^(a+1) ∧ ¬ Z m) := by
  have h := high_row hw
  have up := price_upper p h a
  have s : Steep (2^a*m) := by
    unfold Steep
    rw [Nat.pow_succ] at up
    omega
  obtain ⟨c,d,x,e⟩ := s.entry
  have pre := e.prefix_length s r p h
  have lo : 2^c ≤ Q (2^a*m) := Nat.le_of_dvd (Nat.succ_pos _) e.dyadic.1
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) pre
  by_cases z : Z m
  · have u := entry_bound z a 0
    rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at u
    exact .inl ⟨by unfold Q at *;omega,z⟩
  refine .inr ⟨Nat.le_antisymm up ?_,z⟩
  apply Nat.le_of_not_gt
  intro bad
  have ca : c=a := by
    by_cases less : a<c
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show a+1≤c by omega)
      omega
    omega
  subst c
  have dd : d=0 := by
    by_cases one : 1 ≤ d
    · have huge := Nat.mul_le_mul_left (2^a) (Nat.add_le_add_left
        (Nat.pow_le_pow_right (by decide : 0 < 3) one) 1)
      rw [Nat.pow_succ] at bad
      have := e.price
      omega
    omega
  subst d
  have orig := e.atPoint
  rw [Nat.pow_zero,Nat.one_mul] at orig
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) orig
  exact z (same.symm ▸ e.zero)

private theorem weight_rows (hw : 500*3^k*2^a < W (2^a*m)+2) :
    125*3^k < W m+2 := by
  have up := smooth_le m a 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul] at up
  rw [Nat.mul_comm] at hw
  have := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le hw up)
  omega

theorem rows (r : m%4=2) (p : Signal m) (hw : 500*3^k*2^a < W (2^a*m)+2) (le : j ≤ k) :
    (m/3^j)%4=2 ∧ Signal (m/3^j) ∧ 500*2^a < W (2^a*(m/3^j))+2 := by
  have h := weight_rows hw
  have dv := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show j ≤ k+1 by omega)) (p.tower h).1
  have eq := Nat.mul_div_cancel' dv
  have rem : (m/3^j)%4=2 := by
    have odd : 3^j%4=1 ∨ 3^j%4=3 := by
      have mod : 3^j%2=1 := by rw [Nat.pow_mod];simp
      omega
    have ob := Nat.mul_mod (3^j) (m/3^j) 4
    rw [eq,r] at ob
    rcases odd with u|u <;> rw [u] at ob <;> omega
  refine ⟨rem,(p.rows h le).1,?_⟩
  have up := smooth_le (2^a*(m/3^j)) 0 j
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul,Nat.mul_left_comm (3^j),eq] at up
  apply Nat.lt_of_mul_lt_mul_left (a := 3^j)
  rw [Nat.mul_left_comm,← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))) (Nat.lt_of_lt_of_le hw up)

theorem band (r : m%4=2) (p : Signal m) (hw : 500*3^k*2^a < W (2^a*m)+2) :
    3^(k+1) ∣ m ∧
    (∀ j, j ≤ k → Q (2^a*m/3^j)=2^a ∨ Q (2^a*m/3^j)=2^(a+1)) ∧
    (∀ j, j+1 ≤ k → Q (2^a*m/3^j)+Q (2^a*m/3^(j+1)) = 3*2^a) := by
  have dv := (p.tower (weight_rows hw)).1
  have labels (j : Nat) (le : j ≤ k) :
      (Q (2^a*m/3^j)=2^a ∧ Z (m/3^j)) ∨ (Q (2^a*m/3^j)=2^(a+1) ∧ ¬ Z (m/3^j)) := by
    obtain ⟨rem,q,high⟩ := rows r p hw le
    rw [Nat.mul_div_assoc _ (Nat.dvd_trans (Nat.pow_dvd_pow 3 (by omega : j ≤ k+1)) dv)]
    exact read rem q high
  refine ⟨dv,fun j le => (labels j le).imp And.left And.left,fun j le => ?_⟩
  obtain ⟨_,q,high⟩ := rows r p hw (show j ≤ k by omega)
  have flip := q.flip (high_row high)
  rw [Nat.div_div_eq_div_mul,← Nat.pow_succ] at flip
  rcases labels j (by omega) with ⟨u,z⟩|⟨u,z⟩ <;>
    rcases labels (j+1) le with ⟨v,y⟩|⟨v,y⟩
  · exact False.elim ((flip.mp z) y)
  · rw [u,v,Nat.pow_succ];omega
  · rw [u,v,Nat.pow_succ];omega
  exact False.elim (z (flip.mpr y))

/-- The active row need not be identified separately when an
optimal entry has already been supplied. -/
theorem Entry.band {b : Nat} (e : Entry n a b m) (r : m%4=2)
    (hw : 500*3^k*Q n < W n+2) :
    3^(k+1) ∣ n ∧
    (∀ j, j ≤ k → Q (n/3^j)=2^a ∨ Q (n/3^j)=2^(a+1)) ∧
    (∀ j, j+1 ≤ k → Q (n/3^j)+Q (n/3^(j+1))=3*2^a) := by
  have big : Steep n := by
    have low : 250 ≤ 500*3^k := Nat.le_trans (by decide)
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ low) hw
  have lo : 2^a ≤ Q n := Nat.le_of_dvd (Nat.succ_pos _) e.dyadic.1
  have high := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (500*3^k) lo) hw
  rw [e.atPoint] at high ⊢
  obtain ⟨dv,other⟩ := Edge14.band (preserved r b) (e.chain big r).signal high
  exact ⟨Nat.dvd_mul_left_of_dvd dv _,other⟩

end IMark.Long.Edge14
