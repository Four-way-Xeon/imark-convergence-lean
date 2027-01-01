import IMark.Research.Edge23Band
import IMark.Research.Neighbours23

/-!
# Consecutive high labels fill a quotient square

At the first dyadic row two consecutive high labels give two winning
centres m and m/3. Then m/2 is losing. Under the one-sided hypotheses
this pattern passes to m/6. A run down the diagonal supplies a whole
square of losing left neighbours by vertical propagation.
-/

namespace IMark.Long.Edge23

open OffsetGrid Tracks

variable {n k i j : Nat}

/-- The two successive centres are winning. -/
structure Miss (n : Nat) : Prop where
  pair : Pair n
  first : ¬Z n
  next : ¬Z (n/3)

theorem Miss.step (a : Miss n) (h : 222 ≤ W n) :
    6 ∣ n ∧ Miss (n/6) := by
  have sz := large (by omega : 36 ≤ W n)
  have e := a.pair.even
  obtain ⟨m,q⟩ := a.pair.step (by omega)
  have ht := third_weight m
  have dv := (q.step (by omega)).1
  have z := forces_half a.pair (by omega) a.first a.next
  have low := double_le (n/2)
  rw [Nat.mul_div_cancel' (by omega : 2 ∣ n)] at low
  have half := ((centre (by omega : 36 ≤ W (n/2))).mp z).1
  have h₆ : ¬Z (n/6) := quotient_ne (.inr rfl) (by omega : 0 < n/6)
    (by rwa [show 3*(n/6)=n/2 by omega] : Z (3*(n/6)))
  have h₉ : Z (n/9) := by
    apply Classical.byContradiction
    intro off
    have hz := forces_half q (by omega) a.next (by rwa [show n/3/3 = n/9 by omega])
    exact h₆ (by rwa [show n/6 = n/3/2 by omega])
  refine ⟨by omega,?_,h₆,?_⟩
  · rw [show n/6=n/2/3 by omega]
    exact (half.step (by omega)).2
  exact quotient_ne (.inl rfl) (by omega : 0 < n/6/3)
    (by rwa [show 2*(n/6/3)=n/9 by omega] : Z (2*(n/6/3)))

theorem Miss.diagonal (a : Miss n) (h : 224*6^k ≤ W n+2) :
    6^k ∣ n ∧ ∀ i, i ≤ k → Miss (n/6^i) := by
  induction k generalizing n with
  | zero =>
    refine ⟨by simp,fun i le => ?_⟩
    simpa [show i=0 by omega] using a
  | succ k ih =>
    have pos := Nat.pow_pos (n := k) (by decide : 0 < 6)
    rw [Nat.pow_succ] at h
    obtain ⟨dv,next⟩ := a.step (by omega)
    have up := smooth_le (n/6) 1 1
    rw [Nat.pow_one,Nat.pow_one,← Nat.mul_assoc 2 3,Nat.mul_div_cancel' dv] at up
    obtain ⟨d,q⟩ := ih next (by omega)
    constructor
    · rw [Nat.pow_succ']
      have := Nat.mul_dvd_mul (Nat.dvd_refl 6) d
      rwa [Nat.mul_div_cancel' dv] at this
    rintro (_|i) hi
    · simpa using a
    rw [Nat.pow_succ',← Nat.div_div_eq_div_mul]
    exact q _ (by omega)

private theorem high_cell (dv : 6^k ∣ n) (h : 224*6^k ≤ W n+2)
    (a : i ≤ k) (b : j ≤ k) : 222 ≤ W (n/2^i/3^j) := by
  have dv' : 2^i*3^j ∣ 6^k := by
    rw [show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a) (Nat.pow_dvd_pow _ b)
  have mul := Nat.mul_div_cancel' (Nat.dvd_trans dv' dv)
  have up := smooth_le (n/2^i/3^j) i j
  rw [Nat.div_div_eq_div_mul,← Nat.mul_assoc,mul,← Nat.mul_assoc] at up
  have ub := Nat.le_of_dvd (Nat.pow_pos (by decide)) dv'
  have lower : (2^i*3^j)*224 ≤ W n+2 := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ub) h
  rw [Nat.div_div_eq_div_mul]
  have := Nat.le_of_mul_le_mul_left (Nat.le_trans lower up) (denom_pos i j)
  omega

private theorem column (dv : 6^k ∣ n) (h : 224*6^k ≤ W n+2)
    (a : i ≤ k) (b : j ≤ k) : Pair (n/2^i/3^j) ↔ Pair (n/2^i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h0 := high_cell dv h a (by omega : j ≤ k)
    have fact : 2^i*3^(j+1) ∣ n := by
      rw [show 6^k = 2^k*3^k from Nat.mul_pow 2 3 k] at dv
      exact Nat.dvd_trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ a) (Nat.pow_dvd_pow _ b)) dv
    have three : 3 ∣ n/2^i/3^j := by
      obtain ⟨x,eq⟩ := fact
      rw [eq,Nat.pow_succ,Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
        Nat.mul_assoc,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
      exact Nat.dvd_mul_right _ _
    rw [Nat.pow_succ,← Nat.div_div_eq_div_mul,← ih (by omega)]
    refine ⟨?_,fun p => (p.step (by omega)).2⟩
    intro p
    have t := p.up (by rw [Nat.mul_div_cancel' three];omega)
    rwa [Nat.mul_div_cancel' three] at t

theorem Miss.square (a : Miss n) (h : 224*6^k ≤ W n+2) :
    6^k ∣ n ∧ ∀ i j, i ≤ k → j ≤ k → Pair (n/2^i/3^j) := by
  obtain ⟨d,diag⟩ := a.diagonal h
  refine ⟨d,fun i j ia ja => (column d h ia ja).mpr ((column d h ia ia).mp ?_)⟩
  rw [Nat.div_div_eq_div_mul,← Nat.mul_pow]
  exact (diag i ia).pair

theorem Miss.patch (a : Miss n) (h : 224*6^k ≤ W n+2) :
    Neighbours23.Patch false n k := by
  have := Nat.pow_pos (n := k) (by decide : 0 < 6)
  have size := large (by omega : 36 ≤ W n)
  obtain ⟨d,p⟩ := a.square h
  exact ⟨by omega,d,fun i j le => (p i j (by omega) (by omega)).first⟩

end IMark.Long.Edge23
