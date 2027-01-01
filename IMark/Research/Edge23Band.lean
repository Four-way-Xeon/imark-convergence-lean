import IMark.Research.Edge23Dyadic

/-!
# Two possible weights across a ternary interval

The first dyadic quotient carrying a pair of losing left neighbours
is stable under exact thirds while there is sufficient weight on
the left. The outcome at that quotient distinguishes the two
possible weights. Consecutive low values and three consecutive high
values are both impossible.
-/

namespace IMark.Long.Edge23

open OffsetGrid Multiples

variable {n m a r j k : Nat}

/-- The point being tested is 2^r·m. The first quotient with a
pair of losing left neighbours is m. -/
structure First (m r : Nat) : Prop where
  pair : Pair m
  least : ∀ a x, 2^r*m = 2^a*x → Pair x → r ≤ a

theorem minimum (e : n = 2^a*m) (p : Pair m) :
    ∃ r x, n = 2^r*x ∧ First x r ∧ r ≤ a := by
  induction a using Nat.strongRecOn generalizing m with
  | ind a ih =>
    by_cases prior : ∃ i x, i < a ∧ n = 2^i*x ∧ Pair x
    · obtain ⟨i,x,lt,h,q⟩ := prior
      obtain ⟨r,y,f,first,le⟩ := ih i lt h q
      exact ⟨r,y,f,first,by omega⟩
    refine ⟨a,m,e,⟨p,?_⟩,Nat.le_refl _⟩
    intro i x eq h
    exact Nat.le_of_not_gt fun lt => prior ⟨i,x,lt,e.trans eq,h⟩

private theorem quotient_high (h : 148*2^r < W (2^r*m)+2) : 147 ≤ W m := by
  have le := smooth_le m r 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul] at le
  rw [Nat.mul_comm 148] at h
  have low := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le h le)
  omega

theorem First.descend (f : First m r) (high : 148*2^r < W (2^r*m)+2) :
    3 ∣ m ∧ First (m/3) r := by
  obtain ⟨dv,q⟩ := f.pair.step (Nat.le_trans (by decide) (quotient_high high))
  refine ⟨dv,q,?_⟩
  intro i x eq h
  by_cases le : r ≤ i
  · exact le
  have eq' : 2^r*m = 2^i*(3*x) := by
    calc
      _ = 3*(2^r*(m/3)) := by rw [Nat.mul_left_comm,Nat.mul_div_cancel' dv]
      _ = _ := by rw [eq,Nat.mul_left_comm]
  have hi : 148*2^i < W (2^i*(3*x))+2 := by
    rw [← eq']
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_of_lt (Nat.lt_of_not_ge le)))) high
  exact f.least i _ eq' (h.up (Nat.le_trans (by decide) (quotient_high hi)))

def Q (n : Nat) := weight 2 3 n+1

/-- Each of the two values carries a definite game outcome on
the first row with a pair. -/
theorem First.read (f : First m r) (high : 148*2^r < W (2^r*m)+2) :
    (Q (2^r*m) = 2^r ∧ Z m) ∨ (Q (2^r*m) = 2^(r+1) ∧ ¬ Z m) := by
  have up := f.pair.short (f.descend high).1 (Nat.le_trans (by decide) (quotient_high high)) r
  have h : Steep (2^r*m) := by unfold Steep;omega
  obtain ⟨a,b,x,e⟩ := h.entry
  have law := e.dyadic h
  have le := f.least a _ e.atPoint (e.at_top h).1
  have bound : a+b ≤ r+1 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← law,Nat.pow_succ]
    omega
  by_cases same : a+b = r
  · have aa : a = r := by omega
    have bb : b = 0 := by omega
    have eq := e.atPoint
    rw [aa,bb,Nat.pow_zero,Nat.one_mul] at eq
    have mx := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) eq
    exact .inl ⟨by unfold Q;rw [law,same],mx.symm ▸ e.zero⟩
  have eq : Q (2^r*m) = 2^(r+1) := by unfold Q;rw [law,show a+b = r+1 by omega]
  refine .inr ⟨eq,?_⟩
  intro z
  have lo := entry_bound z r 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at lo
  unfold Q at eq
  rw [Nat.pow_succ] at eq
  have := Nat.pow_pos (n := r) (by decide : 0 < 2)
  omega

/-- The first row is unchanged down a whole run of exact thirds. -/
theorem First.rows (f : First m r) (high : 148*3^k*2^r < W (2^r*m)+2) (le : j ≤ k) :
    3^j*(m/3^j) = m ∧ First (m/3^j) r ∧ 148*2^r < W (2^r*(m/3^j))+2 := by
  induction j with
  | zero =>
    simp only [Nat.pow_zero,Nat.div_one,Nat.one_mul]
    have p := Nat.pow_pos (n := k) (by decide : 0 < 3)
    exact ⟨trivial,f,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ p)) high⟩
  | succ j ih =>
    obtain ⟨eq,g,h⟩ := ih (by omega)
    obtain ⟨dv,step⟩ := g.descend h
    have exact' : 3^(j+1)*(m/3^(j+1)) = m := by
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,Nat.mul_assoc,Nat.mul_div_cancel' dv,eq]
    refine ⟨exact',by rwa [Nat.pow_succ,← Nat.div_div_eq_div_mul],?_⟩
    have up := smooth_le (2^r*(m/3^(j+1))) 0 (j+1)
    rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul,Nat.mul_left_comm (3^(j+1)),exact'] at up
    apply Nat.lt_of_mul_lt_mul_left (a := 3^(j+1))
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))) (Nat.lt_of_lt_of_le high up)

/-- A low label is a losing heap on the quotient row. -/
def Label (n r j : Nat) := Q (n/3^j) = 2^r

structure Band (n r k : Nat) : Prop where
  exact : 2^(r+2)*3^(k+1) ∣ n
  alphabet : ∀ j, j ≤ k → Label n r j ∨ Q (n/3^j) = 2^(r+1)
  separate : ∀ j, j+1 ≤ k → Label n r j → ¬Label n r (j+1)
  cover : ∀ j, j+2 ≤ k → Label n r j ∨ Label n r (j+1) ∨ Label n r (j+2)

theorem label_iff (f : First m r) (high : 148*3^k*2^r < W (2^r*m)+2) (le : j ≤ k) :
    Label (2^r*m) r j ↔ Z (m/3^j) := by
  obtain ⟨eq,g,h⟩ := f.rows high le
  rw [Label, Nat.mul_div_assoc _ (show 3^j ∣ m from ⟨_,eq.symm⟩)]
  rcases g.read h with ⟨a,b⟩|⟨a,b⟩
  · exact iff_of_true a b
  exact iff_of_false (by rw [a]; exact Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide) (by omega))) b

theorem forces_half (p : Pair m) (w : 73 ≤ W m)
    (z : ¬ Z m) (q : ¬ Z (m/3)) : Z (m/2) :=
  Classical.byContradiction fun h => z ((centre (by omega : 36 ≤ W m)).mpr
    ⟨p,(p.step w).1,h,q⟩)

theorem First.band (f : First m r) (high : 148*3^k*2^r < W (2^r*m)+2) :
    Band (2^r*m) r k := by
  constructor
  · obtain ⟨eq,g,h⟩ := f.rows high (Nat.le_refl k)
    have dv := (g.descend h).1
    have td : 3^(k+1) ∣ m := by
      rw [Nat.pow_succ]
      exact eq ▸ Nat.mul_dvd_mul (Nat.dvd_refl _) dv
    have both := ((by decide : Nat.Coprime 4 3).pow_right _).mul_dvd_of_dvd_of_dvd f.pair.even td
    rw [Nat.pow_add,Nat.mul_assoc]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) both
  · intro j le
    obtain ⟨eq,g,h⟩ := f.rows high le
    unfold Label
    rw [Nat.mul_div_assoc _ (show 3^j ∣ m from ⟨_,eq.symm⟩)]
    exact (g.read h).imp And.left And.left
  · intro j le
    obtain ⟨_,g,h⟩ := f.rows high (show j ≤ k by omega)
    have t := (g.descend h).1
    have size := large (Nat.le_trans (by decide) (quotient_high h))
    rw [label_iff f high (by omega : j ≤ k),label_iff f high le,Nat.pow_succ,
      ← Nat.div_div_eq_div_mul]
    intro z
    apply Tracks.quotient_ne (.inr rfl) (by omega)
    rwa [Nat.mul_div_cancel' t]
  intro j le
  obtain ⟨_,g,h⟩ := f.rows high (show j ≤ k by omega)
  obtain ⟨_,g',h'⟩ := f.rows high (show j+1 ≤ k by omega)
  rw [label_iff f high (by omega : j ≤ k),label_iff f high (by omega : j+1 ≤ k),
    label_iff f high le]
  by_cases a : Z (m/3^j)
  · exact .inl a
  by_cases b : Z (m/3^(j+1))
  · exact .inr (.inl b)
  refine .inr (.inr ?_)
  apply Classical.byContradiction
  intro c
  have z₁ := forces_half g.pair (Nat.le_trans (by decide) (quotient_high h)) a
    (by rwa [Nat.div_div_eq_div_mul,← Nat.pow_succ])
  have z₂ := forces_half g'.pair (Nat.le_trans (by decide) (quotient_high h')) b
    (by rwa [Nat.div_div_eq_div_mul,← Nat.pow_succ])
  have size := large (Nat.le_trans (by decide) (quotient_high h))
  have div := (g.descend h).1
  have even := g.pair.even
  rw [Nat.pow_succ,← Nat.div_div_eq_div_mul] at z₂
  apply Tracks.quotient_ne (.inr rfl) (by omega) _ z₂
  rwa [show 3*(m/3^j/3/2)=m/3^j/2 by omega]

/-- The conclusion is about every exact quotient n/3^j in the
indicated interval, using one fixed pair of weights for all of them. -/
theorem band (high : 148*3^k*Q n < W n+2) : ∃ r, Band n r k := by
  have h : Steep n := by
    have w : 74 ≤ 148*3^k := Nat.le_trans (by decide) (Nat.le_mul_of_pos_right _
      (Nat.pow_pos (by decide)))
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ w) high
  obtain ⟨a,b,x,e⟩ := h.entry
  obtain ⟨r,m,eq,f,le⟩ := minimum e.atPoint (e.at_top h).1
  have bound : 2^r ≤ Q n := by
    unfold Q
    rw [e.dyadic h]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have enough := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (148*3^k) bound) high
  rw [eq] at enough ⊢
  exact ⟨r,f.band enough⟩

end IMark.Long.Edge23
