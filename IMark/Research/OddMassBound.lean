import IMark.Research.OddMass

/-!
# A one-directional ternary obstruction to uniform convergence

A complete progression on the row at twice the current scale rules
out the left exceptions used in the weighted estimate. Only the top
two doubled rows need to be complete for the lower bound. At those
two levels an unblocked centre would contradict synchronization.
Every resulting half gate can be charged to an odd zero centre.
-/

namespace IMark.Long.OddMass

open Tracks

variable {a q n k m i j c : Nat}

/-- In the doubled interval, prescribe the residue three places after
twice the centre. Lower and upper margins do not grow with depth. -/
def Right (a n : Nat) : Prop :=
  ∀ x, 2*a ≤ x+260 → x ≤ 2*a+20*n+360 → x%5 = (2*a+3)%5 → value 2 3 x = 0

theorem Right.strip (h : Right a n) (ha : 144 ≤ a) : Strip a n := by
  intro x lo hi eq hz
  exact quotient_ne (.inl rfl) (by omega) (h (2*x) (by omega) (by omega) (by omega)) hz

private theorem Right.center (h : Right a n)
    (lo : 2*a ≤ m) (hi : m ≤ 2*a+20*n) (e : m%5 = (2*a)%5) :
    value 2 3 m ≠ 0 := by
  intro z
  exact add_v_ne (by decide) z (h (m+3) (by omega) (by omega) (by omega))

/-- When the centre is even, the previous centre on its progression
must already be a zero. The only possible division at m-3 would
point to a left exception on the lower row. -/
theorem even_previous (h₀ : Strip a n) (h₁ : Strip (3*a) (3*n)) (ha : 144 ≤ a)
    (lo : 3*a ≤ m) (hi : m ≤ 3*a+30*n) (e : m%5 = (3*a)%5)
    (even : m%2 = 0) (z : value 2 3 m = 0) : value 2 3 (m-5) = 0 := by
  apply Classical.byContradiction
  intro absent
  have nz : value 2 3 (m-3) ≠ 0 := sub_v_ne (by decide) (by omega) z
  have n₁ : value 2 3 (m-3-3) ≠ 0 := h₁ _ (by omega) (by omega) (by omega)
  have n₂ : value 2 3 (m-3-2) ≠ 0 := by rwa [show m-3-2 = m-5 by omega]
  rcases gate_cases (gate_of_ne (by decide) (by decide) (by omega) nz n₁ n₂) with
    ⟨hd,_⟩|⟨hd,hz⟩
  · omega
  exact h₀ _ (by omega) (by omega) (by omega) hz

private theorem at_most (q n i : Nat) (hi : i < n) : weight (q+10*i) ≤ total q n := by
  rw [show n = i+(n-i) by omega,total_add,show n-i = n-i-1+1 by omega,total]
  omega

/-- Number of odd centres reserved for one synchronization test. -/
def span (c : Nat) := c/20+2

private theorem occupied (h₀ : Right a n) (h₁ : Right (3*a) (3*n)) (ha : 144 ≤ a)
    (hc : PaperBound 2 3 c) (odd : q%2 = 1) (eq : q%5 = (3*a)%5)
    (lo : 3*a ≤ q) (hi : q+10*span c ≤ 3*a+30*n) : 1 ≤ total q (span c) := by
  apply Nat.le_of_not_gt
  intro small
  have miss (i : Nat) (ix : i < span c) : value 2 3 (q+10*i) ≠ 0 := by
    intro z
    have := weight_pos z
    have := at_most q _ i ix
    omega
  have half (m : Nat) (l : q ≤ m) (r : m < q+10*span c) (e : m%5 = q%5) :
      value 2 3 m ≠ 0 := by
    intro z
    by_cases even : m%2 = 0
    · have zp := even_previous (h₀.strip ha) (h₁.strip (by omega)) ha
        (by omega) (by omega) (by omega) even z
      apply miss ((m-q)/10) (by omega)
      rwa [show q+10*((m-q)/10) = m-5 by omega]
    apply miss ((m-q)/10) (by omega)
    rwa [show q+10*((m-q)/10) = m by omega]
  have free : Bands.Free 2 3 (2*q) (2*q+20*span c-1) (2*q) := by
    intro m l r e gate
    rcases gate_cases gate with ⟨hd,z⟩ | ⟨hd,z⟩
    · exact half _ (by omega) (by omega) (by omega) z
    exact h₀.center (by omega) (by omega) (by omega) z
  let m := 2*q+5*((c+10)/5)
  have l : 2*q+c+6 ≤ m := by unfold m; omega
  have r : m ≤ 2*q+20*span c-1 := by unfold m span; omega
  have z := free.after (.inr ⟨rfl,rfl⟩) hc l r (by unfold m; omega)
  exact h₁.center (by omega) (by omega) (by unfold m; omega) z

/-- Disjoint intervals of length span c each contribute at least one
unit. No excess factor is charged for converting even to odd centres. -/
theorem coverage (h₀ : Right a n) (h₁ : Right (3*a) (3*n)) (ha : 144 ≤ a)
    (odd : a%2 = 1) (hc : PaperBound 2 3 c) :
    3*n ≤ span c*(total (3*a) (3*n)+1) := by
  have prefix_bound (i : Nat) (hi : i*span c ≤ 3*n) :
      i ≤ total (3*a) (i*span c) := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [Nat.succ_mul i] at hi ⊢
      have h := occupied (q := 3*a+10*(i*span c)) h₀ h₁ ha hc
        (by omega) (by omega) (by omega) (by omega)
      have := ih (by omega)
      rw [total_add]
      omega
  let i := (3*n)/span c
  have h := Nat.div_mul_le_self (3*n) (span c)
  change i*span c ≤ 3*n at h
  have mx := prefix_bound i h
  have lower : i ≤ total (3*a) (3*n) := by
    rw [show 3*n = i*span c+(3*n-i*span c) by omega,total_add]
    omega
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_mul_div_succ (3*n) (by unfold span; omega)))
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ lower))

/-- Only the top two levels require complete progressions. -/
structure Witness (a n k : Nat) : Prop where
  large : 144 ≤ a
  odd : a%2 = 1
  length : 1 ≤ n
  lower : Tower a n (k+1)
  upper : Right (3^k*a) (3^k*n)
  top : Right (3^(k+1)*a) (3^(k+1)*n)

theorem Witness.bound (h : Witness a n k) (hc : PaperBound 2 3 c) :
    3*300^k ≤ 299^k*(613*span c) := by
  have ha := h.large
  have ho := h.odd
  have hn := h.length
  have h₁ := h.top
  rw [scaled k a,scaled k n] at h₁
  have hp : 144 ≤ 3^k*a := Nat.le_trans ha
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  have low := coverage h.upper h₁ hp (dilate (by omega) ho k).2 hc
  rw [← scaled k a,← scaled k n] at low
  have high := h.lower.estimate (by omega) ho
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    3*300^k*n = 100^k*(3^(k+1)*n) := by
      rw [show (300:Nat) = 100*3 by decide,Nat.mul_pow,Nat.pow_succ]
      ac_rfl
    _ ≤ 100^k*(span c*(total (3^(k+1)*a) (3^(k+1)*n)+208)) :=
      Nat.mul_le_mul_left _ (Nat.le_trans low (Nat.mul_le_mul_left _ (by omega)))
    _ = span c*(100^k*(total (3^(k+1)*a) (3^(k+1)*n)+208)) := by ac_rfl
    _ ≤ span c*(299^k*(405*n+208)) := Nat.mul_le_mul_left _ high
    _ ≤ span c*(299^k*(613*n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 299^k*(613*span c)*n := by ac_rfl

set_option exponentiation.threshold 300 in
theorem Witness.exponential (h : Witness a n (299*k)) (hc : PaperBound 2 3 c) :
    3*2^k ≤ 613*span c := by
  have e : 299^299*2 ≤ 300^299 := by decide +kernel
  have hpow := Nat.pow_le_pow_left e k
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.pow_mul] at hpow
  have le := Nat.le_trans (Nat.mul_le_mul_left 3 hpow) (h.bound hc)
  rw [Nat.mul_left_comm 3] at le
  exact Nat.le_of_mul_le_mul_left le (Nat.pow_pos (by decide))

/-- Complete progressions on a single ternary chain suffice. -/
theorem witness_of_right (ha : 144 ≤ a) (ho : a%2 = 1) (hn : 1 ≤ n)
    (h : ∀ j, j ≤ k+1 → Right (3^j*a) (3^j*n)) : Witness a n k := by
  refine ⟨ha,ho,hn,?_,h _ (by omega),h _ (by omega)⟩
  intro j hj
  exact (h j hj).strip (Nat.le_trans ha
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

theorem no_bound (h : ∀ k, ∃ a n, Witness a n k) : ¬ ∃ c, PaperBound 2 3 c := by
  rintro ⟨c,hc⟩
  obtain ⟨a,n,w⟩ := h (299*(613*span c))
  have := w.exponential hc
  have := Nat.lt_pow_self (n := 613*span c) (by decide : 1 < 2)
  omega

end IMark.Long.OddMass
