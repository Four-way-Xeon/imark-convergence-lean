import IMark.Research.Edge14Drop

/-!
# Exact origins of the first game's signals on 2 modulo 4

Tripling preserves this residue class. Whenever the upper weight
is at least 124, the upper signal is equivalent to the lower one
and the outcome flips if the signal is present. Each high signal
therefore has a unique origin with weight between 41 and 123.
The heap sizes at these origins may be large.

At a steep drop an optimal losing quotient that is 2 modulo 4
can use at most one division by three.
-/

namespace IMark.Long.Edge14

open OffsetGrid Multiples

variable {m n x a b i j k : Nat}

theorem reversible (h : 124 ≤ W n) (r : n%4=2 ∨ n%4=3) :
    Signal n ↔ 3 ∣ n ∧ Signal (n/3) :=
  ⟨fun p => p.third h,fun p => from_third h r p.1 p.2⟩

theorem preserved (r : m%4=2) (i : Nat) : (3^i*m)%4=2 := by
  induction i with
  | zero => simpa using r
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega

/-- A chain includes the signal at its root but imposes its
weight condition exclusively on the subsequent levels. -/
structure Chain (m k : Nat) : Prop where
  residue : m%4=2
  active : Signal m
  high : ∀ i, i < k → 124 ≤ W (3^(i+1)*m)

theorem Chain.restrict (c : Chain m k) (le : j ≤ k) : Chain m j :=
  ⟨c.residue,c.active,fun i lt => c.high i (by omega)⟩

theorem Chain.extend (c : Chain m k) (h : 124 ≤ W (3^(k+1)*m)) :
    Chain m (k+1) := by
  refine ⟨c.residue,c.active,fun i lt => ?_⟩
  rcases Nat.lt_or_eq_of_le (show i ≤ k by omega) with lo|rfl
  · exact c.high i lo
  exact h

theorem Chain.signal (c : Chain m k) : Signal (3^k*m) := by
  induction k with
  | zero => simpa using c.active
  | succ k ih =>
    apply from_third (c.high k (by omega)) (.inl (preserved c.residue _))
    · rw [Nat.pow_succ',Nat.mul_assoc]
      exact Nat.dvd_mul_right _ _
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact ih (c.restrict (by omega))

theorem Chain.phase (c : Chain m k) : Z (3^k*m) ↔ (Z m ↔ k%2=0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := ih (c.restrict (by omega))
    rw [c.signal.flip (c.high k (by omega)),Nat.pow_succ',Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 3),step]
    by_cases ev : k%2=0
    · simp [ev,show (k+1)%2≠0 by omega]
    simp [ev,show (k+1)%2=0 by omega]

structure Source (m k : Nat) : Prop extends Chain m k where
  low : W m < 124

private theorem Source.le (p : Source m i) (q : Source x j) (eq : 3^i*m=3^j*x) :
    i ≤ j := by
  apply Nat.le_of_not_gt
  intro gt
  have e : i = j+(i-j-1+1) := by omega
  rw [e,Nat.pow_add,Nat.mul_assoc] at eq
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) eq
  have high := p.high (i-j-1) (by omega)
  rw [same] at high
  exact Nat.not_lt_of_ge high q.low

theorem Source.unique (p : Source m i) (q : Source x j) (eq : 3^i*m=3^j*x) :
    i=j ∧ m=x := by
  have same := Nat.le_antisymm (p.le q eq) (q.le p eq.symm)
  subst j
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) eq⟩

theorem Source.range (p : Source m k) (pos : 0 < k) : 41 ≤ W m ∧ W m < 124 := by
  have h := p.high 0 pos
  rw [Nat.pow_one] at h
  have := triple_le m
  exact ⟨by omega,p.low⟩

theorem source (r : n%4=2) (p : Signal n) : ∃ m k, n=3^k*m ∧ Source m k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : W n < 124
    · exact ⟨n,0,by simp,⟨⟨r,p,fun _ h => by omega⟩,small⟩⟩
    obtain ⟨dv,q⟩ := p.third (by omega)
    obtain ⟨m,k,e,s⟩ := ih (n/3) (by omega) (by omega) q
    have eq : n=3^(k+1)*m := by rw [Nat.pow_succ',Nat.mul_assoc,← e,Nat.mul_div_cancel' dv]
    exact ⟨m,k+1,eq,⟨s.toChain.extend (by rw [← eq];omega),s.low⟩⟩

/-- The final decision on a high row is equivalent to the
starting phase of its unique low-weight origin. -/
theorem origin (r : n%4=2) (hw : 124 ≤ W n) :
    Z n ↔ ∃ m k, n=3^k*m ∧ Source m k ∧ 41 ≤ W m ∧ (Z m ↔ k%2=0) := by
  constructor
  · intro z
    obtain ⟨m,k,e,s⟩ := source r (signal hw z)
    have pos : 0 < k := by
      cases k with
      | zero =>
        simp only [Nat.pow_zero,Nat.one_mul] at e
        exact False.elim (Nat.not_lt_of_ge (e ▸ hw) s.low)
      | succ k => omega
    exact ⟨m,k,e,s,(s.range pos).1,s.phase.mp (e ▸ z)⟩
  rintro ⟨m,k,rfl,s,_,phase⟩
  exact s.phase.mpr phase

theorem chain_of_high (r : m%4=2) (p : Signal m) (hw : 125*3^k < W (3^k*m)+2) :
    Chain m k := by
  induction k with
  | zero => exact ⟨r,p,fun _ h => by omega⟩
  | succ k ih =>
    have lo := hw
    rw [Nat.pow_succ',Nat.mul_assoc 3 (3^k) m] at lo
    have := triple_le (3^k*m)
    exact (ih (by omega)).extend (enough hw)

theorem Entry.chain (e : Entry n a b m) (h : Steep n) (r : m%4=2) : Chain m b := by
  apply chain_of_high r (e.signal h).1
  have up := smooth_le (3^b*m) a 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul,← e.atPoint] at up
  unfold Steep at h
  rw [show 250*Q n = 125*(2*Q n) by omega,e.price] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
  rw [Nat.mul_left_comm]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)))
    (Nat.lt_of_lt_of_le h up)

/-- The two promised costs correspond to at most one third.
The residue hypothesis concerns the losing quotient m. -/
theorem Entry.shallow (e : Entry n a b m) (h : Steep n) (r : m%4=2) : b ≤ 1 := by
  apply Nat.le_of_not_gt
  intro gt
  have p := (e.chain h r).signal
  have hw := (e.chain h r).high (b-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ b)] at hw
  have cut : 2*weight 1 4 n+2 ≤ 4*2^a := by
    by_cases z : Z (3^b*m)
    · have up := entry_bound z a 0
      rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one,← e.atPoint] at up
      omega
    have low : Z (3^b*m/3) := Classical.byContradiction fun no => z ((p.flip hw).mpr no)
    have up := entry_bound low a 1
    rw [Nat.pow_one,Nat.mul_div_cancel' (p.third hw).1,← e.atPoint] at up
    omega
  rw [e.cost] at cut
  have up := Nat.mul_le_mul_left (2^a) (Nat.pow_le_pow_right (by decide : 0 < 3)
    (by omega : 2 ≤ b))
  have := Nat.pow_pos (n := a) (by decide : 0 < 2)
  omega

theorem Entry.power (e : Entry n a b m) (h : Steep n) (r : m%4=2) :
    Q n = 2^(a+b) := by
  have le := e.shallow h r
  have price := e.price
  rcases (by omega : b=0 ∨ b=1) with rfl|rfl
  · rw [Nat.pow_zero] at price
    rw [Nat.add_zero]
    omega
  rw [Nat.pow_one] at price
  rw [Nat.pow_succ]
  omega

end IMark.Long.Edge14
