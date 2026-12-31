import IMark.Research.ComplexityPair
import IMark.PairSharp

/-!
# Uniform convergence does not imply automaticity

An automaton reading the base-`b` representation of a positive integer
from the most significant digit has linear factor complexity. This is the
classical counting argument for automatic sequences, here proved at
lengths `b^k`, which suffice to contradict the quadratic lower bound.
The model allows an arbitrary output at zero and prescribes no behaviour
on representations with leading zeroes.
-/

namespace IMark.Long.Complexity

variable {u v b N x y r i k P : Nat} {f : Nat → Nat}

/-- A deterministic finite automaton with output on positive integers.
`state n` denotes the state after the canonical digits of `n`. The
states for the one-digit positive integers are unconstrained. -/
structure DigitMachine (b N : Nat) (f : Nat → Nat) where
  state : Nat → Fin N
  step : Fin N → Fin b → Fin N
  read : Fin N → Nat
  update : ∀ n, 0 < n → ∀ d : Fin b, state (b*n + d.val) = step (state n) d
  correct : ∀ n, 0 < n → f n = read (state n)

/-- Existence of a machine with a finite number of states. -/
def Automatic (b : Nat) (f : Nat → Nat) : Prop :=
  ∃ N, Nonempty (DigitMachine b N f)

namespace DigitMachine

private theorem digit_split (b x i k : Nat) :
    b^(k+1)*x+i = b*(b^k*x+i/b) + i%b := by
  rw [Nat.mul_add, Nat.pow_succ]
  rw [show b*(b^k*x) = b^k*b*x by ac_rfl, Nat.add_assoc, Nat.div_add_mod]

/-- Appending the same suffix to two positive prefixes in the same state
gives identical states. Suffixes may start with any number of zeroes. -/
theorem append_digits (M : DigitMachine b N f) (hb : 1 < b) (hx : 0 < x) (hy : 0 < y)
    (hs : M.state x = M.state y) (hi : i < b^k) :
    M.state (b^k*x+i) = M.state (b^k*y+i) := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by simpa using hi
    simpa [this] using hs
  | succ k ih =>
    have hq : i/b < b^k := by
      rw [Nat.pow_succ] at hi
      exact (Nat.div_lt_iff_lt_mul (by omega)).mpr hi
    have h₁ := Nat.mul_pos (Nat.pow_pos (n := k) (by omega : 0 < b)) hx
    have h₂ := Nat.mul_pos (Nat.pow_pos (n := k) (by omega : 0 < b)) hy
    let d : Fin b := ⟨i%b, Nat.mod_lt _ (by omega)⟩
    rw [digit_split b, digit_split b y, M.update _ (Nat.add_pos_left h₁ _) d,
      M.update _ (Nat.add_pos_left h₂ _) d, ih hq]

theorem aligned_blocks (M : DigitMachine b N f) (hb : 1 < b) (hx : 0 < x) (hy : 0 < y)
    (hs : M.state x = M.state y) (hi : i < b^k) :
    f (b^k*x+i) = f (b^k*y+i) := by
  have hp : 0 < b^k := Nat.pow_pos (by omega)
  have h₁ := Nat.mul_pos hp hx
  have h₂ := Nat.mul_pos hp hy
  rw [M.correct _ (by omega), M.correct (b^k*y+i) (by omega),
    M.append_digits hb hx hy hs hi]

private def residual (P x : Nat) : Nat := if x < P then x else P+x%P

private theorem residual_lt (hP : 0 < P) (x : Nat) : residual P x < 2*P := by
  unfold residual
  have h := Nat.mod_lt x hP
  split <;> omega

private def key (M : DigitMachine b N f) (P x : Nat) : Nat :=
  residual P x + 2*P * ((M.state (x/P)).val + N * (M.state (x/P+1)).val)

private theorem key_lt (M : DigitMachine b N f) (hP : 0 < P) (x : Nat) :
    M.key P x < 2*P*(N*N) :=
  pair_lt (residual_lt hP x)
    (pair_lt (M.state _).isLt (M.state _).isLt)

private theorem same_key (M : DigitMachine b N f) (hb : 1 < b)
    (he : M.key (b^k) x = M.key (b^k) y) (hi : i < b^k) :
    f (x+i) = f (y+i) := by
  have hp : 0 < b^k := Nat.pow_pos (by omega)
  obtain ⟨hr, hs⟩ := pair_unique (residual_lt hp x) (residual_lt hp y) he
  obtain ⟨h₀, h₁⟩ := pair_unique (M.state (x/b^k)).isLt (M.state (y/b^k)).isLt hs
  unfold residual at hr
  have hx₀ := Nat.zero_le (x%b^k)
  have hy₀ := Nat.zero_le (y%b^k)
  split at hr <;> split at hr
  · rw [hr]
  · omega
  · omega
  · have hx := Nat.div_pos (by omega : b^k ≤ x) hp
    have hy := Nat.div_pos (by omega : b^k ≤ y) hp
    have hdx := Nat.div_add_mod x (b^k)
    have hdy := Nat.div_add_mod y (b^k)
    have hm := Nat.mod_lt x hp
    by_cases h : x%b^k+i < b^k
    · have e := M.aligned_blocks hb hx hy (Fin.ext h₀) h
      rwa [show b^k*(x/b^k)+(x%b^k+i) = x+i by omega,
        show b^k*(y/b^k)+(x%b^k+i) = y+i by omega] at e
    · have hz : x%b^k+i-b^k < b^k := by omega
      have e := M.aligned_blocks hb (Nat.succ_pos _) (Nat.succ_pos _) (Fin.ext h₁) hz
      rw [Nat.mul_succ, Nat.mul_succ (b^k) (y/b^k),
        show b^k*(x/b^k)+b^k+(x%b^k+i-b^k) = x+i by omega,
        show b^k*(y/b^k)+b^k+(x%b^k+i-b^k) = y+i by omega] at e
      exact e

/-- A block of length `b^k` crosses at most two aligned blocks.
Their states and the initial residue suffice to identify it. -/
theorem count (M : DigitMachine b N (value u v)) (hb : 1 < b) (k : Nat) :
    factorCount u v (b^k) ≤ 2*b^k*(N*N) :=
  count_by_codes (M.key (b^k)) (M.key_lt (Nat.pow_pos (by omega)))
    (fun _ _ he => blockId_eq_iff.mpr (fun _ hi => M.same_key hb he hi))

end DigitMachine

namespace PairExample

/-- The quadratic lower bound contradicts the aligned-block count at
one explicitly chosen power of any proposed base. -/
theorem not_automatic (hb : 1 < b) : ¬ Automatic b (value 1 2) := by
  rintro ⟨N, ⟨M⟩⟩
  let k := 324^2 * 2 * (N*N)
  have hk : k < b^k := Nat.lt_pow_self hb
  have hp : 0 < b^k := Nat.pow_pos (by omega)
  have e := Nat.le_trans (quadratic_lower (b^k))
    (Nat.mul_le_mul_left _ (M.count hb k))
  have lim : 324^2 * (2*b^k*(N*N)) = k*b^k := by unfold k; ac_rfl
  rw [Nat.pow_two, lim] at e
  exact Nat.not_lt_of_ge e (Nat.mul_lt_mul_of_pos_right hk hp)

private theorem same_sizes (m : Nat) : (moves 1 2 m).length = (IMark.Pair.moves m).length := by
  match m with
  | 0 => rfl
  | 1 => rfl
  | m+2 => simp [moves, IMark.moves, IMark.Pair.moves]

private theorem same_follows (a : Nat) (g : Nat → Nat) :
    Follows 1 2 a g ↔ IMark.Pair.Follows a g := by
  have hd (m : Nat) : divValues 1 2 m = IMark.Pair.options m :=
    List.map_congr_left (fun i _ => formula i)
  unfold Follows IMark.Pair.Follows
  apply forall_congr'
  intro m
  rw [hd, swap_mex (g (m-2))]

private theorem same_legal (a : Nat) (g : Nat → Nat) :
    Legal 1 2 a g ↔ IMark.Pair.Legal a g := by
  simp only [Legal, IMark.Pair.Legal, same_follows, same_sizes]
  constructor
  · intro h
    exact ⟨h.1, h.2 a (by omega) (by omega), h.2 (a+1) (by omega) (by omega)⟩
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm hu
    have he : m = a ∨ m = a+1 := by omega
    rcases he with rfl | rfl
    · exact h.2.1
    · exact h.2.2

/-- Identification of the seed convention with the earlier exact result. -/
theorem same_bound (c : Nat) : PaperBound 1 2 c ↔ IMark.Pair.PaperBound c := by
  simp only [PaperBound, IMark.Pair.PaperBound, same_legal]

/-- Uniform convergence, even with the exact constant known, is compatible
with failure of automaticity in every integer base. -/
theorem convergent_not_automatic :
    PaperBound 1 2 21 ∧ (∀ c, PaperBound 1 2 c → 21 ≤ c) ∧
    ∀ b, 1 < b → ¬ Automatic b (value 1 2) :=
  ⟨(same_bound 21).mpr IMark.Pair.sharp.1,
    fun c h => IMark.Pair.sharp.2 c ((same_bound c).mp h), fun _ => not_automatic⟩

end PairExample

end IMark.Long.Complexity
