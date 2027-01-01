import IMark.Research.GrowthOrbit23Path

/-!
# A deterministic test in one dyadic interval for the second starred game

Start at B = 4^N x. At n, multiply by 3/2 if this stays below 2B.
Otherwise multiply by 3/4. All N steps are exact and every centre
stays in [B,2B). Test only the three offsets −2, +2 and +42.

The existence of passing paths of arbitrary length is equivalent
to unbounded projection weights. Equivalently one may use the
centres 2^(N-j) 3^j x and test just the two offsets −3 and −18.
-/

namespace IMark.Long.GrowthOrbit23

open GrowthSquare

variable {x N i j k B c : Nat} {fixed : Bool}

/-- Keep the next centre in the same dyadic interval. -/
def orbit (B : Nat) : Nat → Nat
  | 0 => B
  | j+1 =>
    let n := orbit B j
    if 3*n < 4*B then 3*n/2 else 3*n/4

def start (N x : Nat) := 4^N*x

private theorem power (N : Nat) : 4^N = 2^(2*N) := by
  rw [Nat.pow_mul]

private theorem down_one (x j : Nat) (hi : 1 ≤ i) :
    2 * place x (i-1) (j+1) = 3 * place x i j := by
  rw [← up_two,Nat.sub_add_cancel hi,up_three]

private theorem down_two (x j : Nat) (hi : 2 ≤ i) :
    4 * place x (i-2) (j+1) = 3 * place x i j := by
  rw [show 4 * place x (i-2) (j+1) = 2*(2*place x (i-2) (j+1)) by omega,
    ← up_two,← up_two,show i-2+1+1 = i by omega,up_three]

/-- The exponent of two has room for all the remaining steps. -/
theorem coordinates (hx : 0 < x) (hj : j ≤ N) :
    ∃ i, 2*(N-j) ≤ i ∧ i ≤ 2*N ∧ orbit (start N x) j = place x i j ∧
      start N x ≤ orbit (start N x) j ∧ orbit (start N x) j < 2*start N x := by
  induction j with
  | zero =>
    have pos : 0 < start N x := Nat.mul_pos (Nat.pow_pos (by decide)) hx
    refine ⟨2*N,by omega,by omega,?_,by rw [orbit]; exact Nat.le_refl _,by rw [orbit]; omega⟩
    simp [orbit,start,power,place]
  | succ j ih =>
    obtain ⟨i,low,high,eq,lo,hi⟩ := ih (by omega)
    rw [orbit]
    dsimp only
    split
    · have rel := down_one x j (by omega : 1 ≤ i)
      exact ⟨i-1,by omega,by omega,by omega,by omega,by omega⟩
    have rel := down_two x j (by omega : 2 ≤ i)
    exact ⟨i-2,by omega,by omega,by omega,by omega,by omega⟩

theorem band (hx : 0 < x) (hj : j ≤ N) :
    start N x ≤ orbit (start N x) j ∧ orbit (start N x) j < 2*start N x := by
  obtain ⟨_,_,_,_,p⟩ := coordinates hx hj
  exact p

theorem step (hx : 0 < x) (hj : j < N) :
    Allowed false (orbit (start N x) j) (orbit (start N x) (j+1)) := by
  obtain ⟨i,low,_,eq,_⟩ := coordinates hx (Nat.le_of_lt hj)
  rw [orbit]
  dsimp only
  split
  · have rel := down_one x j (by omega : 1 ≤ i)
    exact .inl (by omega)
  have rel := down_two x j (by omega : 2 ≤ i)
  exact .inr ⟨rfl,by omega⟩

def BandTest (N x : Nat) := ∀ j, j ≤ N → Marked (orbit (start N x) j)

def PairTest (N x : Nat) := ∀ j, j ≤ N → Pair (place x (N-j) j)

theorem BandTest.path (hx : 0 < x) (h : BandTest N x) : Path false (orbit (start N x)) N := by
  refine ⟨fun j hj => ?_,fun j hj => step hx hj,h⟩
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.pow_pos (by decide)) hx) (band hx hj).1

theorem PairTest.path (hx : 0 < x) (h : PairTest N x) :
    Path true (fun j => place x (N-j) j) N := by
  refine ⟨fun j _ => pos hx _ _,?_,h⟩
  intro j hj
  exact .inl (down_one x j (by omega : 1 ≤ N-j))

theorem BandTest.lower (hx : 0 < x) (h : BandTest N x)
    (len : 6*k+17 ≤ N) (bound : PaperBound 2 3 c) : 10*(2^k-1)+3 ≤ c :=
  (h.path hx).lower len bound

theorem PairTest.lower (hx : 0 < x) (h : PairTest N x)
    (len : 10*k+17 ≤ N) (bound : PaperBound 2 3 c) : 10*(2^k-1)+3 ≤ c :=
  (h.path hx).lower len bound

private theorem shifted (h : OffsetGrid.Unbounded 2 3) (N R : Nat) :
    ∃ x, R < x ∧ ∀ i j, i ≤ 2*N → j ≤ N →
      Marked (place x i j) ∧ Pair (place x i j) := by
  let L := 20*(2^(2*N)*3^N)+42
  obtain ⟨a,ha,s⟩ := ordinary_square (.inr ⟨rfl,rfl⟩) h (2*N) L R
  refine ⟨a+20,by omega,?_⟩
  intro i j hi hj
  let d := 2^i*3^j
  have small : d ≤ 2^(2*N)*3^N := Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) hi) (Nat.pow_le_pow_right (by decide) hj)
  have big : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have sample := s i j (by omega) (by omega)
  have eq : place (a+20) i j = place a i j+20*d := by
    unfold place d
    rw [Nat.mul_add,Nat.mul_comm _ 20]
  rw [eq]
  unfold Marked Pair L at *
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [Nat.add_sub_assoc (by omega)]
    exact (sample _ (by omega)).mpr (by omega)
  · rw [Nat.add_assoc]
    exact (sample _ (by omega)).mpr (by omega)
  · rw [Nat.add_assoc]
    exact (sample _ (by omega)).mpr (by omega)
  · rw [Nat.add_sub_assoc (by omega)]
    exact (sample _ (by omega)).mpr (by omega)
  rw [Nat.add_sub_assoc (by omega)]
  exact (sample _ (by omega)).mpr (by omega)

/-- The two tests can be passed simultaneously, beyond any cutoff. -/
theorem tests (h : OffsetGrid.Unbounded 2 3) (N R : Nat) :
    ∃ x, R < x ∧ BandTest N x ∧ PairTest N x := by
  obtain ⟨x,hx,s⟩ := shifted h N R
  refine ⟨x,hx,?_,fun j hj => (s _ _ (by omega) hj).2⟩
  intro j hj
  obtain ⟨i,_,le,eq,_⟩ := coordinates (by omega : 0 < x) hj
  rw [eq]
  exact (s i j le hj).1

theorem band_iff : (∀ N, ∃ x, 0 < x ∧ BandTest N x) ↔ OffsetGrid.Unbounded 2 3 := by
  constructor
  · intro all
    apply unbounded (fixed := false)
    intro N
    obtain ⟨x,hx,s⟩ := all N
    exact ⟨_,s.path hx⟩
  intro h N
  obtain ⟨x,hx,s,_⟩ := tests h N 0
  exact ⟨x,hx,s⟩

theorem pair_iff : (∀ N, ∃ x, 0 < x ∧ PairTest N x) ↔ OffsetGrid.Unbounded 2 3 := by
  constructor
  · intro all
    apply unbounded (fixed := true)
    intro N
    obtain ⟨x,hx,s⟩ := all N
    exact ⟨_,s.path hx⟩
  intro h N
  obtain ⟨x,hx,_,s⟩ := tests h N 0
  exact ⟨x,hx,s⟩

theorem arbitrary_iff (b : Bool) : Arbitrary b ↔ OffsetGrid.Unbounded 2 3 := by
  refine ⟨unbounded,?_⟩
  intro h N
  obtain ⟨x,hx,p,q⟩ := tests h N 0
  cases b
  · exact ⟨_,p.path hx⟩
  exact ⟨_,q.path hx⟩

private theorem ratio (hx : 0 < x) (h : j+k+1 ≤ N) :
    ∃ d, 2 ∣ d ∧ d*orbit (start N x) (j+k+1) = 3^(k+1)*orbit (start N x) j := by
  induction k with
  | zero =>
    rcases step hx h with a|⟨_,a⟩
    · exact ⟨2,by decide,a⟩
    exact ⟨4,by decide,a⟩
  | succ k ih =>
    obtain ⟨d,even,eq⟩ := ih (by omega)
    have advance (a : Nat) (e : a*orbit (start N x) (j+k+1+1) = 3*orbit (start N x) (j+k+1)) :
        d*a*orbit (start N x) (j+k+1+1) = 3^(k+1+1)*orbit (start N x) j := by
      rw [Nat.mul_assoc,e,Nat.mul_left_comm,eq,← Nat.mul_assoc 3,← Nat.pow_succ']
    rcases step (j := j+k+1) hx (by omega : j+k+1 < N) with a|⟨_,a⟩
    · exact ⟨_,Nat.dvd_mul_right_of_dvd even 2,advance _ a⟩
    exact ⟨_,Nat.dvd_mul_right_of_dvd even 4,advance _ a⟩

private theorem apart {d m n q : Nat} (ne : d ≠ q) (eq : d*n = q*m) :
    n ≤ q*((m-n)+(n-m)) := by
  rw [Nat.mul_add,Nat.mul_sub,Nat.mul_sub]
  rcases Nat.lt_or_gt_of_ne ne with a|a
  · have v := Nat.mul_le_mul_right n (show d+1 ≤ q by omega)
    rw [Nat.add_mul,Nat.one_mul] at v
    omega
  have v := Nat.mul_le_mul_right n (show q+1 ≤ d by omega)
  rw [Nat.add_mul,Nat.one_mul] at v
  omega

/-- Centres a positive distance k apart in time differ by at least
B/3^k in space. The two truncated subtractions sum to the absolute
difference. -/
theorem spacing (hx : 0 < x) (hk : 0 < k) (h : j+k ≤ N) :
    start N x ≤ 3^k*((orbit (start N x) j-orbit (start N x) (j+k))+
      (orbit (start N x) (j+k)-orbit (start N x) j)) := by
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨d,even,eq⟩ := ratio (j := j) (k := k) hx h
    have ne : d ≠ 3^(k+1) := by
      intro same
      have v := ((by decide : Nat.Coprime 2 3).pow_right (k+1)).dvd_of_dvd_mul_left
        (n := 1) (by rw [Nat.mul_one,← same]; exact even)
      omega
    exact Nat.le_trans (band hx h).1 (apart ne eq)

theorem distinct (hx : 0 < x) (hij : i < j) (hj : j ≤ N) :
    orbit (start N x) i ≠ orbit (start N x) j := by
  intro eq
  have sep := spacing (j := i) (k := j-i) hx (by omega) (by omega : i+(j-i) ≤ N)
  rw [Nat.add_sub_of_le (Nat.le_of_lt hij),eq] at sep
  have pos : 0 < start N x := Nat.mul_pos (Nat.pow_pos (by decide)) hx
  simp at sep
  omega

end IMark.Long.GrowthOrbit23
