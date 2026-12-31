import IMark.Research.ComplexityGapGraph

/-!
# Bounded gaps from a supplied digit automaton

The finite table check is proved equivalent to the existence of a
uniform upper bound on waiting times. A negative result gives a fixed
positive prefix and an arithmetic progression of suffix lengths on
which every continuation fails. See Cobham's gap theorem and
Rigo–Waxweiler (arXiv:0907.0624) for the classical gap dichotomy.
-/

namespace IMark.Gaps

variable {b N n x y i k r : Nat} {s : Fin N} {B : Nat → Bool}

/-- Every closed interval `[a,a+r]` contains a hit. -/
def Bounded (B : Nat → Bool) (r : Nat) : Prop :=
  ∀ a, ∃ n, a ≤ n ∧ n ≤ a+r ∧ B n = true

/-- The half-open interval `[x*b^k,(x+1)*b^k)` misses entirely. -/
def EmptyBlock (B : Nat → Bool) (b x k : Nat) : Prop :=
  ∀ i < b^k, B (b^k*x+i) = false

/-- The same positive prefix fails on a whole arithmetic progression
of suffix lengths. These blocks have length proportional to their start. -/
def GeometricGaps (B : Nat → Bool) (b : Nat) : Prop :=
  ∃ x i p, 0 < x ∧ 0 < p ∧ ∀ t, EmptyBlock B b x (i+t*p)

namespace Machine

/-- Read the canonical representation from most to least significant digit.
The entry at zero is harmless because correctness only requires positive indices. -/
def run (A : Machine b N) (hb : 1 < b) (n : Nat) : Fin N :=
  if h : n < b then A.first ⟨n,h⟩
  else A.step (run A hb (n/b)) ⟨n%b, Nat.mod_lt _ (by omega)⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) hb

/-- The stream recognized by the digit automaton. -/
def output (A : Machine b N) (hb : 1 < b) (n : Nat) := A.final (A.run hb n)

/-- Correctness of the input machine for an external stream. -/
def Reads (A : Machine b N) (hb : 1 < b) (B : Nat → Bool) : Prop :=
  ∀ n, 0 < n → B n = A.output hb n

variable (A : Machine b N) (hb : 1 < b)

theorem initial (d : Fin b) : A.run hb d.val = A.first d := by
  rw [run, dite_eq_left d.isLt]

theorem advance (hx : 0 < x) (d : Fin b) :
    A.run hb (b*x+d.val) = A.step (A.run hb x) d := by
  have h := Nat.le_mul_of_pos_right b hx
  rw [run, dite_eq_right (by omega)]
  congr 1
  · rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt d.isLt,
      Nat.zero_add]
  · apply Fin.ext
    simp only [Nat.add_comm (b*x), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt d.isLt]

theorem reachable (hx : 0 < x) : A.Reachable (A.run hb x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : x < b
    · rw [run, dite_eq_left h]
      exact ⟨⟨x,h⟩, hx, 0, rfl⟩
    obtain ⟨d, hd, n, w⟩ := ih (x/b) (Nat.div_lt_self hx hb)
      (Nat.div_pos (by omega) (by omega))
    refine ⟨d, hd, n+1, A.join w (m := 1) ?_⟩
    let r : Fin b := ⟨x%b, Nat.mod_lt _ (by omega)⟩
    refine ⟨r, ?_⟩
    have hr := A.advance hb (Nat.div_pos (by omega : b ≤ x) (by omega)) r
    dsimp only [r] at hr
    rw [Nat.div_add_mod] at hr
    exact hr.symm

private theorem expand (k x : Nat) (d : Fin b) (i : Nat) :
    b^k*(b*x+d.val)+i = b^(k+1)*x+(b^k*d.val+i) := by
  rw [Nat.pow_succ, Nat.mul_add, Nat.mul_assoc (b^k) b x, Nat.add_assoc]

/-- Appending `k` digits enumerates a full aligned interval, including
suffixes with leading zeroes. -/
theorem walk_iff (hx : 0 < x) (k : Nat) (s : Fin N) :
    A.Walk k (A.run hb x) s ↔ ∃ i < b^k, A.run hb (b^k*x+i) = s := by
  induction k generalizing x with
  | zero => simp [Walk]
  | succ k ih =>
    have hk : 0 < b^k := Nat.pow_pos (by omega)
    have hpos : 0 < b*x := Nat.mul_pos (by omega) hx
    rw [Walk]
    constructor
    · rintro ⟨d, h⟩
      rw [← A.advance hb hx d] at h
      obtain ⟨i, hi, e⟩ := (ih (by omega)).mp h
      refine ⟨b^k*d.val+i, ?_, by rwa [← expand]⟩
      have hle := Nat.mul_le_mul_left (b^k) (Nat.succ_le_of_lt d.isLt)
      rw [Nat.mul_succ] at hle
      rw [Nat.pow_succ]
      omega
    · rintro ⟨i, hi, e⟩
      have hd : i/(b^k) < b := by
        rw [Nat.div_lt_iff_lt_mul hk, Nat.mul_comm]
        rwa [Nat.pow_succ] at hi
      let d : Fin b := ⟨i/(b^k),hd⟩
      refine ⟨d, ?_⟩
      rw [← A.advance hb hx d]
      apply (ih (by omega)).mpr
      refine ⟨i%(b^k), Nat.mod_lt _ hk, ?_⟩
      rw [expand]
      dsimp only [d]
      rwa [Nat.div_add_mod]

theorem prefix_of_reachable (h : A.Reachable s) : ∃ x, 0 < x ∧ A.run hb x = s := by
  obtain ⟨d, hd, k, hw⟩ := h
  rw [← A.initial hb d] at hw
  obtain ⟨i, _, he⟩ := (A.walk_iff hb hd k s).mp hw
  exact ⟨_, Nat.add_pos_left (Nat.mul_pos (Nat.pow_pos (by omega)) hd) i, he⟩

theorem hit_iff (h : A.Reads hb B) (hx : 0 < x) (k : Nat) :
    A.Hit k (A.run hb x) ↔ ∃ i < b^k, B (b^k*x+i) = true := by
  have hp : 0 < b^k*x := Nat.mul_pos (Nat.pow_pos (by omega)) hx
  constructor
  · rintro ⟨s, hw, hs⟩
    obtain ⟨i, hi, rfl⟩ := (A.walk_iff hb hx k s).mp hw
    exact ⟨i, hi, by rw [h _ (by omega), output, hs]⟩
  · rintro ⟨i, hi, he⟩
    rw [h _ (by omega), output] at he
    exact ⟨_, (A.walk_iff hb hx k _).mpr ⟨i, hi, rfl⟩, he⟩

/-- A positive check supplies a bound for every starting position,
including zero, whose value was allowed to be arbitrary. -/
theorem bounded_of_check (h : A.Reads hb B) (hc : A.check = true) :
    Bounded B (2*b^cutoff N) := by
  intro a
  let P := b^cutoff N
  let z := a/P+1
  have hp : 0 < P := Nat.pow_pos (by omega)
  have hz : 0 < z := Nat.succ_pos _
  have e := A.check_iff.mp hc _ (A.reachable hb hz)
  obtain ⟨i, hi, hit⟩ := (A.hit_iff hb h hz _).mp e
  have lo : a ≤ P*z := by
    have hm := Nat.mod_lt a hp
    have ha := Nat.div_add_mod a P
    unfold z
    rw [Nat.mul_succ]
    omega
  have top : P*z ≤ a+P := by
    unfold z
    rw [Nat.mul_succ]
    have ht := Nat.mul_div_le a P
    omega
  change i < P at hi
  change ∃ n, a ≤ n ∧ n ≤ a+2*P ∧ B n = true
  exact ⟨P*z+i, by omega, by omega, hit⟩

/-- A negative check supplies infinitely many completely empty aligned
blocks with the same positive prefix. -/
theorem gaps_of_failed (h : A.Reads hb B) (hc : A.check = false) :
    GeometricGaps B b := by
  have no : ¬ ∀ q, A.Reachable q → A.Hit (cutoff N) q := by
    intro yes
    have := A.check_iff.mpr yes
    simp [hc] at this
  obtain ⟨q, hq⟩ := Classical.not_forall.mp no
  obtain ⟨hreach, hmiss⟩ := Classical.not_imp.mp hq
  obtain ⟨i, p, z, hp, _, hw, hg⟩ := A.misses_forever (by omega) hmiss
  have hr : A.Reachable z := by
    obtain ⟨d, hd, k, hw'⟩ := hreach
    exact ⟨d,hd,k+i,A.join hw' hw⟩
  obtain ⟨a,ha,rfl⟩ := A.prefix_of_reachable hb hr
  refine ⟨a, cutoff N-i, p, ha, hp, ?_⟩
  intro t j hj
  apply Bool.eq_false_iff.mpr
  intro he
  exact hg t ((A.hit_iff hb h ha _).mpr ⟨j,hj,he⟩)

end Machine

theorem GeometricGaps.unbounded (h : GeometricGaps B b) (hb : 1 < b) (r : Nat) :
    ¬ Bounded B r := by
  obtain ⟨x, i, p, hx, hp, bad⟩ := h
  intro hbound
  let k := i+r*p
  let a := b^k*x
  have le : r ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right _ hp) (Nat.le_add_left _ _)
  have hwidth : r < b^k := Nat.lt_of_le_of_lt le (Nat.lt_pow_self hb)
  obtain ⟨n, hn, ht, hit⟩ := hbound a
  have miss := bad r (n-a) (by change n-a < b^k; omega)
  change B (a+(n-a)) = false at miss
  rw [Nat.add_sub_of_le hn, hit] at miss
  contradiction

/-- Bounded gaps of a specified automatic stream are decidable by a
Boolean computation on the input tables. -/
theorem Machine.decides (A : Machine b N) (hb : 1 < b) (h : A.Reads hb B) :
    A.check = true ↔ ∃ r, Bounded B r := by
  constructor
  · exact fun hc => ⟨_, A.bounded_of_check hb h hc⟩
  · rintro ⟨r, hr⟩
    cases hc : A.check with
    | true => rfl
    | false => exact False.elim ((A.gaps_of_failed hb h hc).unbounded hb _ hr)

/-- No external correctness assumption is needed for the machine's
own stream. -/
theorem Machine.decides_output (A : Machine b N) (hb : 1 < b) :
    A.check = true ↔ ∃ r, Bounded (A.output hb) r :=
  A.decides hb (fun _ _ => rfl)

/-- The classical gap dichotomy with explicit aligned blocks on the
negative side. -/
theorem Machine.dichotomy (A : Machine b N) (hb : 1 < b) (h : A.Reads hb B) :
    Bounded B (2*b^cutoff N) ∨ GeometricGaps B b := by
  cases hc : A.check with
  | true => exact Or.inl (A.bounded_of_check hb h hc)
  | false => exact Or.inr (A.gaps_of_failed hb h hc)

/-- A waiting time sublinear in the start, expressed without real limits. -/
def Sublinear (B : Nat → Bool) : Prop :=
  ∀ d, 0 < d → ∃ n, ∀ a ≥ n, ∃ t, a ≤ t ∧ t ≤ a+a/d ∧ B t = true

theorem GeometricGaps.not_sublinear (h : GeometricGaps B b) (hb : 1 < b) :
    ¬ Sublinear B := by
  obtain ⟨x, i, p, hx, hp, bad⟩ := h
  intro sub
  obtain ⟨n, hn⟩ := sub (x+1) (by omega)
  let k := i+n*p
  let a := b^k*x
  have hk : n ≤ k := Nat.le_trans (Nat.le_mul_of_pos_right n hp) (Nat.le_add_left _ _)
  have hs : n ≤ a := Nat.le_trans (Nat.le_trans hk (Nat.le_of_lt (Nat.lt_pow_self hb)))
    (Nat.le_mul_of_pos_right (b^k) hx)
  have hw : a/(x+1) < b^k := by
    rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_succ]
    have hpos : 0 < b^k := Nat.pow_pos (by omega)
    unfold a
    omega
  obtain ⟨t, ht, ht', hit⟩ := hn a hs
  have miss := bad n (t-a) (by change t-a < b^k; omega)
  change B (a+(t-a)) = false at miss
  rw [Nat.add_sub_of_le ht, hit] at miss
  contradiction

theorem Bounded.sublinear (h : Bounded B r) : Sublinear B := by
  intro d hd
  refine ⟨r*d, ?_⟩
  intro a ha
  have hr := (Nat.le_div_iff_mul_le hd).mpr ha
  obtain ⟨x, hx, ht, hit⟩ := h a
  exact ⟨x,hx,by omega,hit⟩

/-- A binary stream is automatic when some table recognizes all its
positive terms. The choice of a value at zero does not affect gaps. -/
def Automatic (B : Nat → Bool) : Prop :=
  ∃ b N, ∃ hb : 1 < b, ∃ A : Machine b N, A.Reads hb B

theorem Automatic.bounded_of_sublinear (h : Automatic B) (hs : Sublinear B) :
    ∃ r, Bounded B r := by
  obtain ⟨b,N,hb,A,hA⟩ := h
  rcases A.dichotomy hb hA with h | h
  · exact ⟨_, h⟩
  · exact False.elim (h.not_sublinear hb hs)

end IMark.Gaps
