import IMark.Research.SixWavesSharpCells

/-!
# Short full-value synchronization windows

The three subtraction chains modulo three are independent. Two settle
after a bounded delay by SixWaves.off. On the remaining chain the
five-cell test below is enough. Two instances lie near 9z/2 and 6z.
-/

namespace IMark.Long.SixWaves.Sharp
open Tracks
local notation "G" => value 3 15
variable {z a b t x m n : Nat} {f : Nat → Nat}

/-- Absolute starting heap of a common full tail. -/
def Done (a t : Nat) : Prop := ∀ f, Follows 3 15 a f → ∀ m, t ≤ m → f m = G m

theorem finish (late : a+63 ≤ t) (align : t ≤ 3*b ∧ 3*b ≤ t+2)
    (win : ∀ n, b ≤ n → n ≤ b+4 → Fixed a n) : Done a t := by
  intro f hf m hm
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases d : 3 ∣ m
    · by_cases first : m < t+15
      · have eq := win (m/3) (by omega) (by omega) f hf
        rwa [show 3*(m/3)=m by omega] at eq
      rw [hf m (by omega),real_follows (by decide) (by decide) a m (by omega),
        ih (m-15) (by omega) (by omega),ih (m-3) (by omega) (by omega)]
    exact off hf (by omega) d

theorem inner (h : Band z) (lo : z ≤ n) (hi : n+15 ≤ 2*z) (unit : ¬3 ∣ n) : ¬ Z n := by
  have := h.large
  by_cases e : 2 ∣ n
  · intro hit
    have ⟨l,r,_⟩ := (even_unit (by omega) e unit).mp hit
    by_cases d : 3 ∣ n-1
    · exact l (h.high _ (by omega) (by omega) (by omega))
    exact r (h.high _ (by omega) (by omega) (by omega))
  exact no_odd e unit

/-- At x-3 the true third blocks. It forces zeros at x-2 and x+2.
The central two multiples of six have no zero division followers. -/
theorem bridge (h : Band z) (lo : 4*z+36 ≤ x) (hi : x+60 ≤ 6*z)
    (row : x%144 = 12) (early : a+120 ≤ 3*x) : Done a (3*x-6) := by
  have := h.large
  have frame (g : Nat → Nat) (hg : Follows 3 15 a g) :
      g (3*(x-2)) = 0 ∧ g (3*(x-1)) = 1 ∧ g (3*x) = 0 ∧
      g (3*(x+1)) = 1 ∧ g (3*(x+2)) = 0 := by
    have block : G (x-3) = 0 := by
      have z₀ := h.high ((x-3)/3) (by omega) (by omega) (by omega)
      unfold Z at z₀
      rwa [show 3*((x-3)/3) = x-3 by omega] at z₀
    have p : g (3*(x-3)) ≠ 0 := avoid_zero hg (by omega) block
    have l : g (3*(x-6)) = 0 :=
      middle_zero hg (by omega) (by omega)
        (inner h (by omega) (by omega) (by omega))
        (h.low _ (by omega) (by omega) (by omega))
    have c : g (3*x) = 0 :=
      middle_zero hg (by omega) (by omega)
        (inner h (by omega) (by omega) (by omega))
        (no_double (by omega) (by omega) (h.high _ (by omega) (by omega) (by omega)))
    have m : g (3*(x-2)) = 0 :=
      zero hg (by omega) (avoid_zero hg (by omega) (unit_odd (by omega) (by omega)))
        (by rwa [show x-2-1=x-3 by omega]) (unit_even (by omega) (by omega))
        (no_odd (by omega) (by omega))
    have w : g (3*(x+2)) = 0 :=
      zero hg (by omega) (by rwa [show x+2-5=x-3 by omega])
        (avoid_zero hg (by omega) (unit_odd (by omega) (by omega)))
        (unit_even (by omega) (by omega)) (no_odd (by omega) (by omega))
    have o : g (3*(x-1)) = 1 :=
      one hg (by omega) (by omega) (unit_odd (by omega) (by omega))
        (by rw [show x-1-5=x-6 by omega,l]; decide)
        (by rw [show x-1-1=x-2 by omega,m]; decide)
    have q : g (3*(x+1)) = 1 :=
      one hg (by omega) (by omega) (unit_odd (by omega) (by omega))
        (avoid_one hg (by omega) (by omega) (by omega) (Or.inr (by omega)))
        (by rw [show x+1-1=x by omega,c]; decide)
    exact ⟨m,o,c,q,w⟩
  apply finish (b := x-2) (by omega) (by omega)
  intro n l r
  rcases (show n=x-2 ∨ n=x-1 ∨ n=x ∨ n=x+1 ∨ n=x+2 by omega) with
    rfl|rfl|rfl|rfl|rfl
  · exact fixed 0 fun g hg => (frame g hg).1
  · exact fixed 1 fun g hg => (frame g hg).2.1
  · exact fixed 0 fun g hg => (frame g hg).2.2.1
  · exact fixed 1 fun g hg => (frame g hg).2.2.2.1
  exact fixed 0 fun g hg => (frame g hg).2.2.2.2

end IMark.Long.SixWaves.Sharp
