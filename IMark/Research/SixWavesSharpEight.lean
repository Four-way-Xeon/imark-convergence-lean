import IMark.Research.SixWavesSharpWindows

/-!
# A short reset just before the long gap

At x = 8z-18 a pair of true halves fixes cell x-21. Its zero
propagates along the odd multiples of three. A different fixed
zero at x then pins down the missing full values.
-/

namespace IMark.Long.SixWaves.Sharp
open Tracks
local notation "G" => value 3 15
variable {z a x n : Nat} {f : Nat → Nat}

private theorem jump_zero (hf : Follows 3 15 a f) (late : a+30 ≤ 3*n)
    (odd : ¬2 ∣ n) (free : G n ≠ 0) (p : Jump n) : f (3*n) = 0 := by
  apply (scaled_update hf (by omega)).mpr
  exact ⟨fun z => ((scaled_update hf (by omega)).mp z).2.2.2 (by omega) p.1,
    fun z => ((scaled_update hf (by omega)).mp z).2.2.2 (by omega) p.2,free,
    fun e => False.elim (odd e)⟩

theorem carry (hf : Follows 3 15 a f) (late : a+30 ≤ 3*n)
    (odd : ¬2 ∣ n) (free : G n ≠ 0) (p : f (3*(n-6)) = 0) : f (3*n) = 0 := by
  apply (scaled_update hf (by omega)).mpr
  exact ⟨fun z => ((scaled_update hf (by omega)).mp z).2.1
    (by rwa [show n-1-5=n-6 by omega]),
    fun z => ((scaled_update hf (by omega)).mp z).1
    (by rwa [show n-5-1=n-6 by omega]),free,fun e => False.elim (odd e)⟩

theorem final_jump (h : Band z) (eq : n+39=8*z) : Jump n := by
  have := h.large
  have := h.mult
  constructor
  · apply (even_unit (by omega) (by omega) (by omega)).mpr
    refine ⟨h.low _ (by omega) (by omega) (by omega),no_odd (by omega) (by omega),?_⟩
    intro hit
    exact ((even_unit (by omega) (by omega) (by omega)).mp hit).2.1
      (h.high _ (by omega) (by omega) (by omega))
  apply (even_unit (by omega) (by omega) (by omega)).mpr
  exact ⟨no_odd (by omega) (by omega),h.low _ (by omega) (by omega) (by omega),
    no_odd (by omega) (by omega)⟩

private theorem chain (h : Band z) (early : a+147 ≤ 24*z) (hf : Follows 3 15 a f)
    (lo : 8*z ≤ n+39) (hi : n+9 ≤ 8*z) (row : n%6=3) : f (3*n) = 0 := by
  have := h.large
  have := h.mult
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have free := ((real.1 n (by omega)).mp (h.rise (by omega) (by omega) row)).2.2.1
    by_cases first : n+39 = 8*z
    · exact jump_zero hf (by omega) (by omega) free (final_jump h first)
    exact carry hf (by omega) (by omega) free
      (ih (n-6) (by omega) (by omega) (by omega) (by omega))

private theorem diagonal (h : Band z) (eq : x+18 = 8*z) (early : a+147 ≤ 24*z)
    (hf : Follows 3 15 a f) :
    f (3*(x-3)) = 0 ∧ f (3*(x+1)) = 1 ∧ f (3*(x+3)) = 0 ∧ f (3*(x+5)) = 1 ∧ f (3*(x+9)) = 0 := by
  have := h.large
  have := h.mult
  have prev : f (3*(x-3)) = 0 := chain h early hf (by omega) (by omega) (by omega)
  have mid : f (3*x) = 0 :=
    middle_zero hf (by omega) (by omega)
      (no_double (by omega) (by omega) (h.high _ (by omega) (by omega) (by omega)))
      (h.low _ (by omega) (by omega) (by omega))
  have front : f (3*(x+3)) = 0 := chain h early hf (by omega) (by omega) (by omega)
  have last : f (3*(x+9)) = 0 := chain h early hf (by omega) (by omega) (by omega)
  have l : f (3*(x+1)) = 1 :=
    one hf (by omega) (by omega) (unit_odd (by omega) (by omega))
      (avoid_one hf (by omega) (by omega) (by omega) (.inl (by omega)))
      (by rw [show x+1-1=x by omega,mid]; decide)
  have r : f (3*(x+5)) = 1 :=
    one hf (by omega) (by omega) (unit_odd (by omega) (by omega))
      (by rw [show x+5-5=x by omega,mid]; decide)
      (avoid_one hf (by omega) (by omega) (by omega) (.inl (by omega)))
  exact ⟨prev,l,front,r,last⟩

theorem eight (h : Band z) (early : a+147 ≤ 24*z) : Done a (24*z-33) := by
  have := h.large
  let x := 8*z-18
  have eq : x+18 = 8*z := by unfold x; omega
  have q := fun (f : Nat → Nat) (hf : Follows 3 15 a f) => diagonal h eq (by omega) hf
  have o : Fixed a (x+1) := fixed 1 fun g hg => (q g hg).2.1
  have p : Fixed a (x-3) := fixed 0 fun g hg => (q g hg).1
  have b : Fixed a (x+2) := next (by omega) (by rwa [show x+2-5=x-3 by omega]) o
  have c : Fixed a (x+3) := fixed 0 fun g hg => (q g hg).2.2.1
  have e : Fixed a (x+5) := fixed 1 fun g hg => (q g hg).2.2.2.1
  have u : Fixed a (x+6) := next (by omega) o e
  have v : Fixed a (x+7) := next (by omega) b u
  have w : Fixed a (x+8) := next (by omega) c v
  have y : Fixed a (x+9) := fixed 0 fun g hg => (q g hg).2.2.2.2
  have i : Fixed a (x+10) := next (by omega) e y
  have j : Fixed a (x+11) := next (by omega) u i
  apply finish (b := x+7) (by omega) (by omega)
  intro n l r
  rcases (show n=x+7 ∨ n=x+8 ∨ n=x+9 ∨ n=x+10 ∨ n=x+11 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · exact v
  · exact w
  · exact y
  · exact i
  exact j

end IMark.Long.SixWaves.Sharp
