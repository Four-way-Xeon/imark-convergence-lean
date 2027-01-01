import IMark.Research.GrowthOrbit23Step

/-!
# Interpolation below a rational path

Away from the endpoints every path has enough powers of two and
three for the local test. Halving the centres repeatedly fills a
triangle of nonzero positions. Following both exact division moves
inside that triangle gives an exponential lower bound on any
uniform convergence bound.
-/

namespace IMark.Long.GrowthOrbit23

open OffsetGrid Tracks

structure Path (fixed : Bool) (f : Nat → Nat) (N : Nat) : Prop where
  pos : ∀ j, j ≤ N → 0 < f j
  step : ∀ j, j < N → Allowed fixed (f j) (f (j+1))
  sample : ∀ j, j ≤ N → Sample fixed (f j)

def node (f : Nat → Nat) (i j : Nat) := f j / 2^i

variable {f : Nat → Nat} {N i j k c : Nat} {fixed : Bool}

theorem limits (b : Bool) : 1 ≤ lag b ∧ lag b ≤ 5 := by cases b <;> decide

namespace Path

variable (p : Path fixed f N)
include p

theorem twos (h : j+i ≤ N) : 2^i ∣ f j := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    have div := ih (j := j+1) (by omega)
    apply ((by decide : Nat.Coprime 2 3).pow_left (i+1)).dvd_of_dvd_mul_left
    rcases p.step j (by omega) with a|⟨_,a⟩
    · rw [← a,Nat.pow_succ']
      exact Nat.mul_dvd_mul_left 2 div
    · rw [← a,Nat.pow_succ',show 4*f (j+1) = 2*(2*f (j+1)) by omega]
      exact Nat.mul_dvd_mul_left 2 (Nat.dvd_mul_left_of_dvd div 2)

theorem threes (h : j ≤ N) : 3^j ∣ f j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have div := Nat.mul_dvd_mul_left 3 (ih (by omega))
    rw [← Nat.pow_succ'] at div
    rcases p.step j h with a|⟨_,a⟩
    · rw [← a] at div
      exact ((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left div
    · rw [← a] at div
      exact ((by decide : Nat.Coprime 3 4).pow_left _).dvd_of_dvd_mul_left div

theorem exact (h : j+i ≤ N) : 2^i * node f i j = f j := Nat.mul_div_cancel' (p.twos h)

theorem fit (lo : 8 ≤ j) (hi : j+i+9 ≤ N) :
    ∃ x, 96 ≤ x ∧ node f i j = 15552*x := by
  have two : 2^9 ∣ node f i j := by
    apply Nat.dvd_div_of_mul_dvd
    rw [← Nat.pow_add]
    exact p.twos (by omega)
  have three : 3^8 ∣ node f i j := by
    apply (((by decide : Nat.Coprime 3 2).pow_left 8).pow_right i).dvd_of_dvd_mul_left
    rw [p.exact (by omega)]
    exact Nat.dvd_trans (Nat.pow_dvd_pow 3 lo) (p.threes (by omega))
  have positive : 0 < node f i j := Nat.div_pos
    (Nat.le_of_dvd (p.pos j (by omega)) (p.twos (by omega))) (Nat.pow_pos (by decide))
  obtain ⟨a,h⟩ := (by decide : Nat.Coprime (2^9) (3^8)).mul_dvd_of_dvd_of_dvd two three
  change node f i j = 3359232*a at h
  exact ⟨216*a,by omega,by omega⟩

theorem scaled (hi : j+1+i ≤ N) : Allowed fixed (node f i j) (node f i (j+1)) := by
  have a (d : Nat) (e : d*f (j+1) = 3*f j) : d*node f i (j+1) = 3*node f i j := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2) (n := i))
    rw [Nat.mul_left_comm, p.exact hi, Nat.mul_left_comm _ 3, p.exact (by omega),e]
  exact (p.step j (by omega)).imp (a _) fun ⟨u,w⟩ => ⟨u,a _ w⟩

/-- A loss of three or five path steps per halving suffices. -/
theorem fill (lo : 8 ≤ j) (hi : j+lag fixed*i+9 ≤ N) : Sample fixed (node f i j) := by
  induction i generalizing j with
  | zero => simpa [node] using p.sample j (by omega)
  | succ i ih =>
    rw [Nat.mul_succ] at hi
    have scale := Nat.le_mul_of_pos_left i (limits fixed).1
    obtain ⟨x,hx,a⟩ := p.fit (i := i) lo (by omega)
    let g := fun t => node f i (j+t)
    have initial : g 0 = 15552*x := a
    have steps (t : Nat) (ht : t < lag fixed) : Allowed fixed (g t) (g (t+1)) :=
      p.scaled (j := j+t) (by omega)
    have known (t : Nat) (ht : t ≤ lag fixed) : Sample fixed (g t) := ih (by omega) (by omega)
    have result := interpolate hx initial steps known
    rw [node,Nat.pow_succ,← Nat.div_div_eq_div_mul,← node,a,show 15552*x/2 = 7776*x by omega]
    exact result

theorem live (lo : 8 ≤ j) (hi : j+lag fixed*i+9 ≤ N) : value 2 3 (node f i j) ≠ 0 := by
  have samp := p.fill lo hi
  have scale := Nat.le_mul_of_pos_left i (limits fixed).1
  obtain ⟨x,hx,a⟩ := p.fit (i := i) lo (by omega)
  intro z
  cases fixed with
  | false =>
    have m : Marked (node f i j) := samp
    exact add_u_ne (by decide) z m.2.1
  | true =>
    have m : Pair (node f i j) := samp
    exact sub_v_ne (by decide) (by omega) z m.1

end Path

/-- The budget spent when dividing by three may require two
additional halvings but also moves one step back on the path. -/
def budget (fixed : Bool) := 2*lag fixed-1

theorem budget_eq (fixed : Bool) : budget fixed + 1 = 2*lag fixed := by
  have := (limits fixed).1
  unfold budget
  omega

namespace Path

variable (p : Path fixed f N)
include p

theorem estimate (lo : k+8 ≤ j) (hi : j+lag fixed*i+budget fixed*k+9 ≤ N) :
    2^(k+1) ≤ weight 2 3 (node f i j)+1 ∧ 5*2^(k+1) ≤ node f i j := by
  induction k generalizing i j with
  | zero =>
    have w := weight_pos.mpr (p.live (i := i) lo (by omega))
    have scale := Nat.le_mul_of_pos_left i (limits fixed).1
    obtain ⟨x,hx,eq⟩ := p.fit (i := i) lo (by omega)
    omega
  | succ k ih =>
    rw [Nat.mul_succ] at hi
    have cost := budget_eq fixed
    have lag_pos := (limits fixed).1
    have scale := Nat.le_mul_of_pos_left i lag_pos
    obtain ⟨x,hx,eq⟩ := p.fit (j := j) (i := i) (by omega) (by omega)
    have w := p.live (j := j) (i := i) (by omega) (by omega)
    have half := ih (j := j) (i := i+1) (by omega) (by rw [Nat.mul_succ]; omega)
    have a : node f (i+1) j = node f i j/2 := by
      unfold node
      rw [Nat.pow_succ,Nat.div_div_eq_div_mul]
    rw [a] at half
    have step := p.scaled (j := j-1) (i := i) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at step
    have third : 2^(k+1) ≤ weight 2 3 (node f i j/3)+1 := by
      rcases step with e|⟨_,e⟩
      · have b : node f (i+1) (j-1) = node f i j/3 := by
          unfold node
          rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
          unfold node at e
          omega
        rw [← b]
        exact (ih (by omega) (by rw [Nat.mul_succ]; omega)).1
      · have b : node f (i+2) (j-1) = node f i j/3 := by
          unfold node
          rw [Nat.pow_add,← Nat.div_div_eq_div_mul]
          unfold node at e
          omega
        rw [← b]
        exact (ih (by omega) (by rw [Nat.mul_add,Nat.mul_comm _ 2]; omega)).1
    rw [weight_eq w,half_exact (by omega),third_exact (by omega),Nat.pow_succ 2 (k+1)]
    omega

/-- A path of N edges pays a fixed endpoint cost and six or ten
more edges for each doubling of the resulting estimate. -/
theorem lower (len : 2*lag fixed*k+17 ≤ N) (bound : PaperBound 2 3 c) :
    10*(2^k-1)+3 ≤ c := by
  have cost : budget fixed*k+k = 2*lag fixed*k := by
    rw [← budget_eq,Nat.add_mul,Nat.one_mul]
  obtain ⟨w,size⟩ := p.estimate (i := 0) (j := k+8) (k := k) (by omega) (by omega)
  rw [Nat.pow_succ] at w size
  have big := Nat.pow_pos (n := k) (by decide : 0 < 2)
  have result := OffsetGrid.bound (n := node f 0 (k+8)) (t := 2*2^k-2) (by decide)
    (by decide) (by decide) bound (by omega) (by omega)
  omega

end Path

def Arbitrary (fixed : Bool) := ∀ N, ∃ f, Path fixed f N

theorem unbounded (h : Arbitrary fixed) : OffsetGrid.Unbounded 2 3 := by
  intro k
  obtain ⟨f,p⟩ := h (2*lag fixed*(k+1)+17)
  have cost : budget fixed*(k+1)+(k+1) = 2*lag fixed*(k+1) := by
    rw [← budget_eq,Nat.add_mul,Nat.one_mul]
  have w := (p.estimate (i := 0) (j := k+1+8) (k := k+1) (by omega) (by omega)).1
  have := Nat.lt_pow_self (n := k+1+1) (by decide : 1 < 2)
  exact ⟨node f 0 (k+1+8),by omega⟩

end IMark.Long.GrowthOrbit23
