import IMark.Research.Transfer14BalanceBridge
import IMark.Research.Transfer14BalanceBook
import IMark.Research.Transfer14Deficit

/-!
# A count criterion for pointwise convergence in the first starred game

Let Z(n) count actual zeros in [5n−1,15n−1). The inequality
Z(n+1) < Z(n)+4 holds infinitely often exactly when the game
converges pointwise. The forward direction uses the classification
of failure. In the reverse direction, an onset of a zero at a
multiple of five forces one of at most thirty nearby tests to fail.
-/

namespace IMark.Long.Rank.Phase14.Balance

open Density IMark.Long.Tracks

variable {n k b : Nat}

def zeros (n : Nat) := count 1 4 (5*n-1) (10*n)

/-- Block shortage cannot increase at k precisely when the next
multiplicative interval gains at least four zeros. -/
theorem growth_iff (hk : 1 ≤ k) : Nonexpanding k ↔ zeros k + 4 ≤ zeros (k+1) := by
  let g := mark 1 4
  have h₀ := total_add g (5*k-1) (10*k) 15
  have h₁ := total_add g (5*k-1) 5 (10*(k+1))
  rw [show 10*k+15 = 5+10*(k+1) by omega, h₁, show 5*k-1+5 = 5*(k+1)-1 by omega,
    show 5*k-1+10*k = 5*(3*k)-1 by omega, show 15 = 5+(5+5) by decide,
    total_add g (5*(3*k)-1) 5 10,
    show 5*(3*k)-1+5 = 5*(3*k+1)-1 by omega,
    total_add g (5*(3*k+1)-1) 5 5, show 5*(3*k+1)-1+5 = 5*(3*k+2)-1 by omega] at h₀
  have cap (a : Nat) := (window_info (u := 1) (v := 4) (.inl ⟨rfl,rfl⟩) (5*a-1)).1
  have := cap k
  have := cap (3*k)
  have := cap (3*k+1)
  have := cap (3*k+2)
  unfold Nonexpanding shortage zeros
  unfold window count at *
  unfold g at h₀
  omega

/-- Under the thirty count tests, a central zero cannot appear immediately
after a nonzero central position. -/
theorem previous (hn : 252 ≤ n) (hw : Around n) (hz : value 1 4 (5*n) = 0) :
    value 1 4 (5*n-5) = 0 := by
  apply Classical.byContradiction
  intro hp
  let x : Witness := ⟨n,hn,hw,hz,hp⟩
  exact impossible x.input_ok

/-- Every new run of central zeros forces a slow increase at one of at
most thirty indices. -/
theorem onset (hn : 252 ≤ n) (hz : value 1 4 (5*n) = 0)
    (hp : value 1 4 (5*n-5) ≠ 0) :
    ∃ d, d ∈ [3,6,9,12,18,36] ∧ ∃ k, n/d ≤ k+2 ∧ k ≤ n/d+2 ∧
      zeros (k+1) < zeros k + 4 := by
  apply Classical.byContradiction
  intro none
  apply hp
  apply previous hn _ hz
  intro d hd k hl hu
  have hlo : 7 ≤ n/d := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  apply (growth_iff (by omega)).mpr
  exact Nat.le_of_not_gt fun e => none ⟨d,hd,k,hl,hu,e⟩

private theorem first (hn : 2 ≤ n) (hz : value 1 4 (5*n) = 0) :
    ∃ m, n/2 < m ∧ m ≤ n ∧ value 1 4 (5*m) = 0 ∧ value 1 4 (5*m-5) ≠ 0 := by
  apply Classical.byContradiction
  intro none
  have down (i : Nat) (hi : n/2 ≤ n-i) : value 1 4 (5*(n-i)) = 0 := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      have h := ih (by omega)
      apply Classical.byContradiction
      intro he
      apply none ⟨n-i,by omega,by omega,h,?_⟩
      rwa [show 5*(n-i)-5 = 5*(n-(i+1)) by omega]
  have h₂ := down (n-2*(n/2)) (by omega)
  have h₁ := down (n-n/2) (by omega)
  rw [show 5*(n-(n-2*(n/2))) = 2*(5*(n/2)) by omega] at h₂
  rw [show n-(n-n/2) = n/2 by omega] at h₁
  exact quotient_ne (Or.inl rfl) (by omega) h₂ h₁

/-- The count obstruction to an arbitrary central zero is at a scale
between one seventy-second and one third, up to additive rounding. -/
theorem obstruction (hn : 504 ≤ n) (hz : value 1 4 (5*n) = 0) :
    ∃ k, n/72 ≤ k+2 ∧ k ≤ n/3+2 ∧ zeros (k+1) < zeros k + 4 := by
  obtain ⟨m,hm,hb,hmz,hmn⟩ := first (by omega) hz
  obtain ⟨d,hd,k,hl,hu,hk⟩ := onset (by omega) hmz hmn
  refine ⟨k,?_,?_,hk⟩
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem noFive_of_growth (h : ∀ k, b ≤ k → zeros k + 4 ≤ zeros (k+1)) : NoFive := by
  refine ⟨5*(72*(b+7)),?_⟩
  intro m hm hd hz
  have he : value 1 4 (5*(m/5)) = 0 := by rwa [Nat.mul_div_cancel' hd]
  obtain ⟨k,hk,_,hl⟩ := obstruction (by omega) he
  exact Nat.not_lt_of_ge (h k (by omega)) hl

/-- A necessary and sufficient growth condition for failure. -/
theorem failure_iff_growth :
    ¬ Pointwise 1 4 ↔ ∃ b, ∀ k, b ≤ k → zeros k + 4 ≤ zeros (k+1) := by
  constructor
  · intro h
    obtain ⟨r,b,_,hb⟩ := Tail.exact_of_failure h
    refine ⟨b,?_⟩
    intro k hk
    have := hb k hk
    have := hb (k+1) (by omega)
    unfold zeros
    omega
  · rintro ⟨_,h⟩
    exact failure_of_no_five (noFive_of_growth h)

/-- The exact count formula from the classification has a converse. -/
theorem failure_iff_exact :
    ¬ Pointwise 1 4 ↔ ∃ r b : Nat, 0 < r ∧ ∀ k, b ≤ k → zeros k + 2*r = 4*k := by
  refine ⟨Tail.exact_of_failure, ?_⟩
  rintro ⟨r,b,_,h⟩
  apply failure_iff_growth.mpr
  refine ⟨b,?_⟩
  intro k hk
  have := h k hk
  have := h (k+1) (by omega)
  omega

/-- Pointwise convergence is equivalent to infinitely many slow increments. -/
theorem pointwise_iff_slow :
    Pointwise 1 4 ↔ ∀ b, ∃ k, b ≤ k ∧ zeros (k+1) < zeros k + 4 := by
  constructor
  · intro hp b
    apply Classical.byContradiction
    intro h
    exact failure_iff_growth.mpr ⟨b,fun k hk => Nat.le_of_not_gt fun e => h ⟨k,hk,e⟩⟩ hp
  · intro h
    apply Classical.byContradiction
    intro hp
    obtain ⟨b,hb⟩ := failure_iff_growth.mp hp
    obtain ⟨k,hk,hl⟩ := h b
    exact Nat.not_lt_of_ge (hb k hk) hl

end IMark.Long.Rank.Phase14.Balance
