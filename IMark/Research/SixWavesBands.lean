import IMark.Research.SixWaves
import IMark.Research.Sparse

/-!
# Self-replicating intervals for {3,15}

For every z = 216·6^k the odd multiples of three in [z-39,2z-15]
are zeros of the scaled sequence, and those in [2z-9,4z-9] are
nonzeros. Even nonmultiples of three inside the second interval
supply a pair of halves that initializes the next zero interval.
-/

namespace IMark.Long.SixWaves

variable {z n m : Nat}

structure Band (z : Nat) : Prop where
  large : 216 ≤ z
  mult : 36 ∣ z
  high : ∀ n, z ≤ n+39 → n+15 ≤ 2*z → n%6 = 3 → Z n
  low : ∀ n, 2*z ≤ n+9 → n+9 ≤ 4*z → n%6 = 3 → ¬Z n

private def prefixBits := 0xe38e28e38e28e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38a38aa8a2aa38aa8a2aa28aa8a2aa38aa8a2aa28aa8a2aa38aa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8a2aa38aa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8e2aa28aa8e28a28aa8e28e38e28e2aa28aa8e28e38e28e38e28e38a38e38e38a38e28e38a38e38e38a38e38e38a38a38aa8a2aa38aa8a2aa28aa8a2aa28aa8e28e38e38a28e3

theorem initial : Band 216 := by
  have bits := Sparse.base_sound (u := 3) (v := 15) (n := 2566) (x := prefixBits)
    (by decide) (by decide) (by decide +kernel)
  have ok (j : Nat) (lt : 3*j < 2566) : prefixBits.testBit (3*j) = true ↔ Z j := by
    simpa [Z] using bits (3*j) lt
  have top : ∀ i : Fin 41, prefixBits.testBit (3*(177+6*i.val)) = true := by
    decide +kernel
  have bot : ∀ i : Fin 73, prefixBits.testBit (3*(423+6*i.val)) = false := by
    decide +kernel
  refine ⟨by decide,by decide,?_,?_⟩
  · intro n lo hi r
    apply (ok _ (by omega)).mp
    let i : Fin 41 := ⟨(n-177)/6,by omega⟩
    have e : 177+6*i.val = n := by unfold i; simp only; omega
    exact e ▸ top i
  intro n lo hi r hit
  let i : Fin 73 := ⟨(n-423)/6,by omega⟩
  have e : 423+6*i.val = n := by unfold i; simp only; omega
  have h := bot i
  rw [e,(ok _ (by omega)).mpr hit] at h
  contradiction

private theorem left (h : Band z) (lo : z ≤ m+4) (hi : m+12 ≤ 2*z)
    (unit : ¬3 ∣ m) : ¬ Z m := by
  have := h.large
  by_cases even : 2 ∣ m
  · intro hit
    obtain ⟨l,r,_⟩ := (even_unit (by omega) even unit).mp hit
    by_cases a : 3 ∣ m-1
    · exact l (h.high _ (by omega) (by have := h.mult; omega) (by omega))
    exact r (h.high _ (by omega) (by omega) (by omega))
  exact no_odd even unit

theorem Band.middle (h : Band z) (lo : 2*z ≤ m+8) (hi : m+24 ≤ 4*z)
    (even : 2 ∣ m) (unit : ¬3 ∣ m) : Z m := by
  have := h.large
  have := h.mult
  apply (even_unit (by omega) even unit).mpr
  refine ⟨?_,?_,left h (by omega) (by omega) (by omega)⟩
  · by_cases a : 3 ∣ m-1
    · exact h.low _ (by omega) (by omega) (by omega)
    exact no_odd (by omega) a
  by_cases a : 3 ∣ m-5
  · exact h.low _ (by omega) (by omega) (by omega)
  exact no_odd (by omega) a

theorem Band.after (h : Band z) : Z (4*z-3) := by
  have := h.large
  have := h.mult
  apply (true_step (by omega) (by omega)).mpr
  exact ⟨no_odd (by omega) (by omega),.inr
    ⟨h.middle (by omega) (by omega) (by omega) (by omega),
     h.middle (by omega) (by omega) (by omega) (by omega)⟩⟩

theorem Band.rise (h : Band z) (lo : 6*z ≤ n+39) (hi : n+15 ≤ 12*z)
    (row : n%6 = 3) : Z n := by
  have := h.large
  have := h.mult
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply (true_step (by omega) row).mpr
    constructor
    · by_cases a : 3 ∣ n/3
      · exact h.low _ (by omega) (by omega) (by omega)
      exact no_odd (by omega) a
    by_cases first : n = 6*z-39
    · exact .inr ⟨h.middle (by omega) (by omega) (by omega) (by omega),
        h.middle (by omega) (by omega) (by omega) (by omega)⟩
    exact .inl (ih _ (by omega) (by omega) (by omega) (by omega))

theorem Band.fall (h : Band z) (lo : 12*z ≤ n+9) (hi : n+9 ≤ 24*z)
    (row : n%6 = 3) : ¬Z n := by
  have := h.large
  have := h.mult
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hit
    obtain ⟨clear,old|jump⟩ := (true_step (by omega) row).mp hit
    · by_cases first : n = 12*z-9
      · exact clear (by rw [show n/3 = 4*z-3 by omega]; exact h.after)
      exact ih _ (by omega) (by omega) (by omega) (by omega) old
    by_cases e : 2 ∣ (n-5)/2
    · have r := ((even_unit (by omega) e (by omega)).mp jump.2).2.1
      exact r (h.rise (by omega) (by omega) (by omega))
    exact no_odd e (by omega) jump.2

theorem Band.grow (h : Band z) : Band (6*z) := by
  have := h.large
  have := h.mult
  exact ⟨by omega,by omega,fun _ l r => h.rise l (by omega),
    fun _ l r => h.fall (by omega) (by omega)⟩

theorem powers (k : Nat) : Band (6^k*216) := by
  induction k with
  | zero => simpa using initial
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact ih.grow

end IMark.Long.SixWaves
