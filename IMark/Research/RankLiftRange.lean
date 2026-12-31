import IMark.Research.RankLiftWalk
import IMark.Research.FiniteScale

/-!
# A finite interval forcing nonzero multiples of five

The nearest multiples of five in the two scale relations are fixed
as soon as the quotient rows enter the tested interval. The walk has
increments of magnitude at most two from its initial value, giving an
explicit bound before the first controlled scale. The two arithmetic
cutoffs then apply to the finite walk.

The final test at a zero can refer to a pair as far as 37 positions
to its right. We reserve 40 positions for that test and its neighbours.
-/

namespace IMark.Long.Rank.Phase

open Lift PhaseScale

variable {P : Nat → Prop} {u N M : Nat} {mul bias : Int}

/-- Room for the one-sided contradiction and the arithmetic cutoff. -/
def beginAt (N : Nat) : Nat :=
  let K := 3*N+70
  max (30*(K+2*twoTime K+N+100)+42) (smallTime K+35)

section Walk
variable [DecidablePred P]

private theorem walk_bound (P : Nat → Prop) [DecidablePred P] (mul : Int)
    (hb : bias = 2 ∨ bias = -2) (n : Nat) :
    -(2*(n : Int)+2) ≤ walk P mul bias n ∧ walk P mul bias n ≤ 2*(n : Int)+2 := by
  induction n with
  | zero => rw [walk]; omega
  | succ n ih =>
    rw [walk]
    split
    · unfold bal
      omega
    · omega

private theorem initial (P : Nat → Prop) [DecidablePred P] (mul : Int)
    (hb : bias = 2 ∨ bias = -2) (K : Nat) :
    let B := (combination P mul bias 4 K + 2)/5
    ∀ n, n ≤ K →
    -((10*K+100 : Nat) : Int) ≤ walk P mul bias n - 5*B ∧
    walk P mul bias n - 5*B ≤ ((10*K+100 : Nat) : Int) := by
  have e : combination P mul bias 4 K =
      2*walk P mul bias K + (-1)*walk P mul bias (K/3) := rfl
  intro B n hn
  unfold B
  have := walk_bound P mul hb n
  have := walk_bound P mul hb K
  have := walk_bound P mul hb (K/3)
  omega

private theorem centered_to (rules : Band P u mul bias N M)
    (hm : mul = 1 ∨ mul = 2) (hb : bias = 2 ∨ bias = -2)
    (hp : ∀ m, P m → value u (5-u) m = 0) (hM : beginAt N ≤ M) :
    ∃ B : Int, ∀ n, smallTime (3*N+70) ≤ n → n+1 ≤ M →
      -1 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ 1 := by
  let K := 3*N+70
  let A := (combination P mul bias 2 K + 2)/5
  let B := (combination P mul bias 4 K + 2)/5
  let y := fun n => walk P mul bias n - 5*B
  have third (n : Nat) (hn : K ≤ n) (hu : n ≤ M) :
      -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2 := by
    have e := rules.offset hm hp 4 (Or.inr rfl) n hn hu
    change small (2*walk P mul bias n + (-1)*walk P mul bias (n/3) - 5*B) at e
    unfold small at e
    unfold y
    omega
  have half (n : Nat) (hn : K ≤ n) (hu : n ≤ M) :
      -2 ≤ 2*y n + y (n/2) - 5*(A-3*B) ∧ 2*y n + y (n/2) - 5*(A-3*B) ≤ 2 := by
    have e := rules.offset hm hp 2 (Or.inl rfl) n hn hu
    change small (2*walk P mul bias n + 1*walk P mul bias (n/2) - 5*A) at e
    unfold small at e
    unfold y
    omega
  have hT := finite_two y K M (initial P mul hb K) third
  have room : 30*(K+2*twoTime K+N+100)+42 ≤ M :=
    Nat.le_trans (Nat.le_max_left _ (smallTime K+35)) hM
  have eq : A = 3*B := by
    by_cases hl : 3*B < A
    · apply False.elim
      apply rules.halfplane hm B 7 (Or.inl rfl) (K+2*twoTime K) room
      intro n hn hu
      change 1 ≤ y n ∧ y n ≤ 2
      have := hT n (by omega) hu
      have := hT (n/2) (by omega) (by omega)
      have := half n (by omega) hu
      omega
    by_cases hh : A < 3*B
    · apply False.elim
      apply rules.halfplane hm B 8 (Or.inr rfl) (K+2*twoTime K) room
      intro n hn hu
      change -2 ≤ y n ∧ y n ≤ -1
      have := hT n (by omega) hu
      have := hT (n/2) (by omega) (by omega)
      have := half n (by omega) hu
      omega
    omega
  have ht : 0 < M := by omega
  have constraints (n : Nat) (hn : K ≤ n) (hu : n ≤ M-1) :
      -1 ≤ y (n+1) - y n ∧ y (n+1) - y n ≤ 1 ∧
      -2 ≤ 2*y n + y (n/2) ∧ 2*y n + y (n/2) ≤ 2 ∧
      -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2 := by
    have hstep := rules.neighbor (n := n) (by unfold K at hn; omega) (by omega)
    have h₂ := half n hn (by omega)
    have h₃ := third n hn (by omega)
    have step : y (n+1) - y n = walk P mul bias (n+1) - walk P mul bias n := by
      unfold y
      omega
    omega
  exact ⟨B, fun n hn hu => finite_small y K (M-1) constraints n hn (by omega)⟩

end Walk

/-- An explicit finite interval where every multiple of five has positive value. -/
theorem Band.no_five (rules : Band P u mul bias N M)
    (game : (u = 2 ∧ mul = 1 ∧ bias = 2) ∨ (u = 1 ∧ mul = 2 ∧ bias = -2))
    (hp : ∀ m, P m → value u (5-u) m = 0) :
    ∀ n, beginAt N ≤ n → n+40 ≤ M → 5 ∣ n → value u (5-u) n ≠ 0 := by
  classical
  intro n hn hu hd hz
  have hm : mul = 1 ∨ mul = 2 := by omega
  have hb : bias = 2 ∨ bias = -2 := by omega
  obtain ⟨B,hB⟩ := centered_to rules hm hb hp (Nat.le_trans hn (by omega))
  unfold beginAt at hn
  dsimp only at hn
  obtain ⟨i,hi,h₅,he⟩ := rules.isolated n (by omega) (by omega) hz
  have exclude (m : Nat) (e : P m) (hr : m = n-35+i ∨ m = n-35+i+(3-u)) :
      False := by
    have eq := congruent (P := P) (mul := mul) (bias := bias) m
    rw [last_pair e] at eq
    have hy := hB m (by omega) (by omega)
    rcases game with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega
  rcases he with h | h
  · exact exclude _ h (Or.inl rfl)
  · exact exclude _ h (Or.inr rfl)

end IMark.Long.Rank.Phase
