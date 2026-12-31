import IMark.Research.RankLiftWalk
import IMark.Research.PhaseScale

/-!
# From the local phase rules to a permanent missing residue

Lift the classes of consecutive marked pairs to an integer walk X,
using the representative in [−2,2] for each increment. The local rules
say that the nearest multiples of five to

* 2 X(n) + X(⌊n/2⌋),
* 2 X(n) − X(⌊n/3⌋)

are eventually constant. Subtracting the second multiple from X centres
the third-scale relation. The two one-sided tests force the half-scale
relation to be centred too. The arithmetic argument in PhaseScale then
confines the walk to [−1,1], excluding any pair containing a multiple
of five. The isolation test turns that into a statement about all zeros.
-/

namespace IMark.Long.Rank.Phase
open Lift

variable {P : Nat → Prop} {n m a g h N s u : Nat} {mul bias : Int}

private theorem bounded (rules : Rules P u mul bias N) (M : Nat) : Band P u mul bias N M :=
  ⟨fun n hn _ => rules.gap n hn,
   fun n g hn _ => rules.jump n g hn,
   fun s n g t hs hn _ => rules.link s n g t hs hn,
   fun n hn _ => rules.isolated n hn,
   fun n s hn _ => rules.side n s hn⟩

section Walk
variable [DecidablePred P]

private theorem offset (rules : Rules P u mul bias N)
    (hm : mul = 1 ∨ mul = 2) (hp : ∀ m, P m → value u (5-u) m = 0)
    (s : Nat) (hs : s = 2 ∨ s = 4) :
    ∃ A : Int, ∀ n, 3*N+70 ≤ n → small (combination P mul bias s n - 5*A) :=
  ⟨(combination P mul bias s (3*N+70)+2)/5,
    fun n hn => (bounded rules n).offset hm hp s hs n hn (Nat.le_refl _)⟩

private theorem halfplane (rules : Rules P u mul bias N) (hm : mul = 1 ∨ mul = 2)
    (B : Int) (s : Nat) (hs : s = 7 ∨ s = 8) (M : Nat)
    (hy : ∀ n, M ≤ n →
      if s = 7 then 1 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ 2
      else -2 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ -1) :
    False :=
  (bounded rules _).halfplane hm B s hs M (Nat.le_refl _) (fun n hn _ => hy n hn)

private theorem centered (rules : Rules P u mul bias N)
    (hm : mul = 1 ∨ mul = 2) (hp : ∀ m, P m → value u (5-u) m = 0) :
    ∃ B : Int, ∃ M, ∀ n, M ≤ n →
      -1 ≤ walk P mul bias n - 5*B ∧ walk P mul bias n - 5*B ≤ 1 := by
  obtain ⟨A,hA⟩ := offset rules hm hp 2 (Or.inl rfl)
  obtain ⟨B,hB⟩ := offset rules hm hp 4 (Or.inr rfl)
  let K := 3*N+70
  let y := fun n => walk P mul bias n - 5*B
  have third (n : Nat) (hn : K ≤ n) :
      -2 ≤ 2*y n - y (n/3) ∧ 2*y n - y (n/3) ≤ 2 := by
    have e := hB n hn
    change small (2*walk P mul bias n + (-1)*walk P mul bias (n/3) - 5*B) at e
    unfold small at e
    unfold y
    omega
  have half (n : Nat) (hn : K ≤ n) :
      -2 ≤ 2*y n + y (n/2) - 5*(A-3*B) ∧ 2*y n + y (n/2) - 5*(A-3*B) ≤ 2 := by
    have e := hA n hn
    change small (2*walk P mul bias n + 1*walk P mul bias (n/2) - 5*A) at e
    unfold small at e
    unfold y
    omega
  obtain ⟨T,hT⟩ := PhaseScale.eventually_two y K third
  have eq : A = 3*B := by
    by_cases hl : 3*B < A
    · apply False.elim
      apply halfplane rules hm B 7 (Or.inl rfl) (K+2*T)
      intro n hn
      change 1 ≤ y n ∧ y n ≤ 2
      have := hT n (by omega)
      have := hT (n/2) (by omega)
      have := half n (by omega)
      omega
    by_cases hh : A < 3*B
    · apply False.elim
      apply halfplane rules hm B 8 (Or.inr rfl) (K+2*T)
      intro n hn
      change -2 ≤ y n ∧ y n ≤ -1
      have := hT n (by omega)
      have := hT (n/2) (by omega)
      have := half n (by omega)
      omega
    omega
  refine ⟨B, PhaseScale.eventually_small y K ?_⟩
  intro n hn
  have hstep := (bounded rules (n+1)).neighbor (n := n) (by unfold K at hn; omega) (Nat.le_refl _)
  have h₂ := half n hn
  have h₃ := third n hn
  have step : y (n+1) - y n = walk P mul bias (n+1) - walk P mul bias n := by
    unfold y
    omega
  omega

end Walk

/-- The common infinite argument. A persistent discrepancy can satisfy
the local tests only if all sufficiently large multiples of five are
nonzero. No regularity or periodicity of the real sequence is assumed. -/
theorem Rules.no_five (rules : Rules P u mul bias N)
    (game : (u = 2 ∧ mul = 1 ∧ bias = 2) ∨ (u = 1 ∧ mul = 2 ∧ bias = -2))
    (hp : ∀ m, P m → value u (5-u) m = 0) :
    ∃ M, ∀ m, M ≤ m → 5 ∣ m → value u (5-u) m ≠ 0 := by
  classical
  have hm : mul = 1 ∨ mul = 2 := by omega
  obtain ⟨B,M,hM⟩ := centered rules hm hp
  refine ⟨N+M+35, ?_⟩
  intro n hn hd hz
  obtain ⟨i,hi,h₅,he⟩ := rules.isolated n (by omega) hz
  have exclude (m : Nat) (hl : M ≤ m) (e : P m)
      (hr : m = n-35+i ∨ m = n-35+i+(3-u)) : False := by
    have eq := congruent (P := P) (mul := mul) (bias := bias) m
    rw [last_pair e] at eq
    have hy := hM m hl
    rcases game with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> omega
  rcases he with h | h
  · exact exclude _ (by omega) h (Or.inl rfl)
  · exact exclude _ (by omega) h (Or.inr rfl)

end IMark.Long.Rank.Phase
