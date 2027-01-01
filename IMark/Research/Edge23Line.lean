import IMark.Research.Edge23Patch

/-!
# A one-row criterion for arbitrarily deep left-neighbour triangles

Test one large weight at n−5 and only k+1 small weights, at the
successive floor halves of n. There is no divisibility hypothesis.
A small weight tests just three possible losing heaps. The
one-sided laws turn any of them into a losing left neighbour of
the half. This produces a horizontal row of such neighbours.
Their vertical propagation fills the whole quotient triangle.
-/

namespace IMark.Long.Edge23

open OffsetGrid
open Neighbours23 (Patch Deep)

variable {n i j k : Nat}

/-- No quotient with two divisions is needed to test Q ≤ 2. -/
theorem cheap : Q n ≤ 2 ↔ Z n ∨ (2 ∣ n ∧ Z (n/2)) ∨ (3 ∣ n ∧ Z (n/3)) := by
  by_cases z : Z n
  · have : ¬ 0 < weight 2 3 n := fun h => weight_pos.mp h z
    exact iff_of_true (by unfold Q;omega) (.inl z)
  unfold Q
  rw [weight_eq z]
  constructor
  · intro le
    by_cases h : 2*weight 2 3 (half n)+n%2 = 0
    · have e : 2 ∣ n := by omega
      rw [half_exact e] at h
      exact .inr (.inl ⟨e,Classical.byContradiction fun a => by
        have := weight_pos.mpr a
        omega⟩)
    have e : 3 ∣ n := by omega
    rw [third_exact e] at le
    exact .inr (.inr ⟨e,Classical.byContradiction fun a => by
      have := weight_pos.mpr a
      omega⟩)
  rintro (a|⟨e,h⟩|⟨e,h⟩)
  · exact False.elim (z a)
  · have : ¬ 0 < weight 2 3 (n/2) := fun s => weight_pos.mp s h
    rw [half_exact e]
    omega
  have : ¬ 0 < weight 2 3 (n/3) := fun s => weight_pos.mp s h
  rw [third_exact e]
  omega

theorem cheap_half (h : 114 ≤ W n+2) (low : Q n ≤ 2) : 12 ∣ n ∧ L (n/2) := by
  rcases cheap.mp low with z|⟨dv,z⟩|⟨dv,z⟩
  · have w : 36 ≤ W n := by omega
    exact ⟨multiple w z,((centre w).mp z).1.second⟩
  · have w := half_weight (by omega : 73 ≤ W n) dv
    have := multiple w z
    exact ⟨by omega,((centre w).mp z).1.first⟩
  have w := third_weight dv
  have enough : 36 ≤ W (n/3) := by omega
  have := multiple enough z
  have l := ((centre enough).mp z).1.second
  have hw := half_weight (by omega : 73 ≤ W n) (by omega)
  refine ⟨by omega,(left hw (by omega)).mpr ?_⟩
  rwa [show n/2/3 = n/3/2 by omega]

structure Strip (n k : Nat) : Prop where
  high : 114*3^k ≤ W n+2
  low : ∀ i, i ≤ k → Q (n/2^i) ≤ 2

theorem Strip.head (s : Strip n k) : 12 ∣ n ∧ L (n/2) := by
  have le := Nat.le_mul_of_pos_right 114 (Nat.pow_pos (n := k) (by decide : 0 < 3))
  exact cheap_half (Nat.le_trans le s.high) (by simpa using s.low 0 (by omega))

theorem Strip.half (s : Strip n (k+1)) : Strip (n/2) k := by
  have dv := s.head.1
  have le := double_le (n/2)
  rw [Nat.mul_div_cancel' (by omega : 2 ∣ n)] at le
  have h := s.high
  rw [Nat.pow_succ] at h
  refine ⟨by omega,fun i hi => ?_⟩
  rw [Nat.div_div_eq_div_mul,← Nat.pow_succ']
  exact s.low _ (by omega)

/-- The k+1 floor halves in the hypothesis necessarily give k+1
exact halves, including the final half in the conclusion. -/
theorem Strip.twos (s : Strip n k) : 2^k ∣ n/2 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have even := s.head.1
    have dv := Nat.mul_dvd_mul (Nat.dvd_refl 2) (ih s.half)
    rw [Nat.pow_succ']
    rwa [Nat.mul_div_cancel' (by omega : 2 ∣ n/2)] at dv

private theorem vertical (p : Pair n) (h : 57*3^k ≤ W n+2) :
    3^k ∣ n ∧ ∀ j, j ≤ k → L (n/3^j) := by
  induction k generalizing n with
  | zero =>
    refine ⟨by simp,fun j le => ?_⟩
    simpa [show j = 0 by omega] using p.first
  | succ k ih =>
    have pos := Nat.pow_pos (n := k) (by decide : 0 < 3)
    rw [Nat.pow_succ] at h
    obtain ⟨m,q⟩ := p.step (by omega)
    have := third_weight m
    obtain ⟨d,loc⟩ := ih q (by omega)
    constructor
    · rw [Nat.pow_succ']
      have dv := Nat.mul_dvd_mul (Nat.dvd_refl 3) d
      rwa [Nat.mul_div_cancel' m] at dv
    rintro (_|j) hj
    · simpa using p.first
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]
    exact loc _ (by omega)

theorem Strip.column (s : Strip n k) :
    3^k ∣ n/2 ∧ ∀ j, j ≤ k → L (n/2/3^j) := by
  cases k with
  | zero =>
    refine ⟨by simp,fun j le => ?_⟩
    simpa [show j=0 by omega] using s.head.2
  | succ k =>
    have dv := s.head.1
    have more := s.half.head.1
    have p : Pair (n/2) := ⟨by omega,s.head.2,s.half.head.2⟩
    have upper := double_le (n/2)
    rw [Nat.mul_div_cancel' (by omega : 2 ∣ n)] at upper
    have := s.high
    exact vertical p (by omega)

theorem Strip.patch (s : Strip n k) : Patch false (n/2) k := by
  have pos := Nat.pow_pos (n := k) (by decide : 0 < 3)
  have h := s.high
  have big := large (by omega : 36 ≤ W n)
  refine ⟨by omega,?_,?_⟩
  · rw [show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k]
    exact (((by decide : Nat.Coprime 2 3).pow_left k).pow_right k).mul_dvd_of_dvd_of_dvd
      s.twos s.column.1
  intro i j le
  have row : Strip (n/2^i) (k-i) := by
    have all (r : Nat) (bound : r ≤ k) : Strip (n/2^r) (k-r) := by
      induction r with
      | zero => simpa using s
      | succ r ih =>
        have next := ih (by omega)
        rw [show k-r = k-(r+1)+1 by omega] at next
        rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
        exact next.half
    exact all _ (by omega)
  have entry := row.column.2 j (by omega)
  rw [show n/2/2^i = n/2^i/2 by rw [Nat.div_div_eq_div_mul,Nat.mul_comm,← Nat.div_div_eq_div_mul]]
  exact entry

theorem strip_iff : (∀ k, ∃ n, Strip n k) ↔ Deep false := by
  constructor
  · intro h k
    obtain ⟨n,s⟩ := h k
    exact ⟨_,s.patch⟩
  intro h k
  obtain ⟨x,p⟩ := h (7+2*k+17)
  have w := weight_before_patch p
  have cmp : 114*3^k ≤ 2^(7+2*k) := by
    rw [Nat.pow_add,Nat.pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
  refine ⟨x/15552,by omega,?_⟩
  intro i hi
  have q := p.below (by omega : i+0+(0+17) ≤ 7+2*k+17)
  rw [Nat.pow_zero,Nat.div_one] at q
  rw [show x/15552/2^i=x/2^i/15552 by rw [Nat.div_div_eq_div_mul,Nat.mul_comm,
    ← Nat.div_div_eq_div_mul]]
  exact (patch_drop q).2

theorem unbounded_of_strips (h : ∀ k, ∃ n, Strip n k) : Unbounded 2 3 :=
  deep_unbounded (strip_iff.mp h)

end IMark.Long.Edge23
