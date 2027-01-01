import IMark.Research.SixWavesPointwise

/-!
# Full values near the resetting windows of {3,15}

Inside the chain of multiples of three, cell n means heap 3n. The
odd and even rules retain the full division values. In particular
some even cells exclude the value 1 whatever the initial history.
-/

namespace IMark.Long.SixWaves.Sharp
open Tracks
local notation "G" => value 3 15
variable {a n i j : Nat} {f : Nat → Nat}

theorem mex_one {l : List Nat} (z : 0 ∈ l) (d : 1 ∉ l) : mex l = 1 := by
  have h₀ : mex l ≠ 0 := fun h => (mex_eq_zero_iff l).mp h z
  have h₁ : ¬1 < mex l := fun h => d (mem_of_lt_mex h)
  omega

theorem mex_two {l : List Nat} (z : 0 ∈ l) (o : 1 ∈ l) (d : 2 ∉ l) :
    mex l = 2 := by
  have h₀ : mex l ≠ 0 := fun h => (mex_eq_zero_iff l).mp h z
  have h₁ : mex l ≠ 1 := fun h => mex_not_mem l (h.symm ▸ o)
  have h₂ : ¬2 < mex l := fun h => d (mem_of_lt_mex h)
  omega

theorem odd_rule (hf : Follows 3 15 a f) (late : a+15 ≤ 3*n) (o : ¬2 ∣ n) :
    f (3*n) = mex [f (3*(n-5)), f (3*(n-1)), G n] := by
  rw [hf _ late, show 3*n-15 = 3*(n-5) by omega,show 3*n-3 = 3*(n-1) by omega]
  simp [divValues, divisions, show ¬2 ∣ 3*n by omega, show 0 < 3*n by omega,
    show 3 ∣ 3*n by omega,show 3*n/3 = n by omega]

theorem even_rule (hf : Follows 3 15 a f) (late : a+15 ≤ 3*n) (e : 2 ∣ n) :
    f (3*n) = mex [f (3*(n-5)), f (3*(n-1)), G (3*(n/2)), G n] := by
  rw [hf _ late, show 3*n-15 = 3*(n-5) by omega,show 3*n-3 = 3*(n-1) by omega]
  simp [divValues, divisions, show 2 ∣ 3*n by omega, show 0 < 3*n by omega,
    show 3 ∣ 3*n by omega,show 3*n/3 = n by omega,
    show 3*n/2 = 3*(n/2) by omega]

theorem excludes (hf : Follows 3 15 a f) (late : a+15 ≤ 3*n) :
    f (3*n) ≠ G n := by
  rw [hf _ late]
  intro eq
  apply mex_not_mem _
  rw [eq]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨n,mem_divisions.mpr ⟨3,by decide,by decide,by omega,by omega,by omega⟩,rfl⟩))

theorem unit_odd (odd : ¬2 ∣ n) (unit : ¬3 ∣ n) : G n = 0 :=
  (Planes.Triple.parity (by decide) (by decide) (by decide) unit).mpr odd

theorem unit_even (e : 2 ∣ n) (unit : ¬3 ∣ n) : G n ≠ 0 :=
  fun z => (Planes.Triple.parity (by decide) (by decide) (by decide) unit).mp z e

private theorem outside (large : 15 ≤ n) (even : 2 ∣ n) (unit : ¬3 ∣ n) :
    G n = mex [0,0,G (n/2)] := by
  rw [real_follows (by decide) (by decide) 0 n (by omega),
    unit_odd (n := n-15) (by omega) (by omega),unit_odd (n := n-3) (by omega) (by omega)]
  simp [divValues, divisions, even, unit, show 0 < n by omega]

theorem two_one (hl : 15 ≤ n) (hd : ¬3 ∣ n) (r : n%4 = 2) : G n = 1 := by
  rw [outside hl (by omega) hd,unit_odd (n := n/2) (by omega) (by omega)]
  decide

theorem unit_one (large : 60 ≤ n) (unit : ¬3 ∣ n)
    (row : n%4 = 2 ∨ n%16 = 8) : G n = 1 := by
  rcases row with r|r
  · exact two_one (by omega) unit r
  have h : G (n/2) ≠ 1 := by
    rw [outside (n := n/2) (by omega) (by omega) (by omega),
      two_one (n := n/2/2) (by omega) (by omega) (by omega)]
    decide
  rw [outside (by omega) (by omega) unit]
  exact mex_one (by simp) (by simp [Ne.symm h])

theorem avoid_one (hf : Follows 3 15 a f) (late : a+15 ≤ 3*n)
    (large : 60 ≤ n) (unit : ¬3 ∣ n) (row : n%4 = 2 ∨ n%16 = 8) :
    f (3*n) ≠ 1 := (unit_one large unit row) ▸ excludes hf late

theorem avoid_zero (hf : Follows 3 15 a f) (late : a+15 ≤ 3*n) (z : G n = 0) :
    f (3*n) ≠ 0 := z ▸ excludes hf late

theorem one (hf : Follows 3 15 a f) (late : a+15 ≤ 3*n)
    (odd : ¬2 ∣ n) (z : G n = 0)
    (l : f (3*(n-5)) ≠ 1) (r : f (3*(n-1)) ≠ 1) : f (3*n) = 1 := by
  rw [odd_rule hf late odd,z]
  exact mex_one (by simp) (by simp [Ne.symm l,Ne.symm r])

theorem zero (hf : Follows 3 15 a f) (late : a+15 ≤ 3*n)
    (l : f (3*(n-5)) ≠ 0) (r : f (3*(n-1)) ≠ 0)
    (third : G n ≠ 0) (half : ¬ Z (n/2)) : f (3*n) = 0 :=
  (scaled_update hf late).mpr ⟨r,l,third,fun _ => half⟩

theorem middle_zero (hf : Follows 3 15 a f) (late : a+30 ≤ 3*n)
    (row : 6 ∣ n) (third : ¬ Z (n/3)) (half : ¬ Z (n/2)) : f (3*n) = 0 := by
  have clear : G n ≠ 0 := by
    unfold Z at third
    rwa [show 3*(n/3)=n by omega] at third
  exact zero hf (by omega)
    (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
    (avoid_zero hf (by omega) (unit_odd (by omega) (by omega))) clear half

theorem real_middle (large : 10 ≤ n) (row : 6 ∣ n)
    (third : ¬ Z (n/3)) (half : ¬ Z (n/2)) : Z n :=
  middle_zero (real_follows (by decide) (by decide) 0) (by omega) row third half

theorem avoid_third (p : 0 < n) (row : 3 ∣ n) (h : Z (n/3)) : ¬ Z n := by
  intro z
  have e : G n = 0 := by unfold Z at h; rwa [show 3*(n/3)=n by omega] at h
  exact quotient_ne (.inr rfl) p z e

/-- The input at a cell is independent of the guessed subtraction history. -/
def Fixed (a n : Nat) : Prop :=
  ∀ f, Follows 3 15 a f → f (3*n) = G (3*n)

theorem fixed (k : Nat) (h : ∀ f, Follows 3 15 a f → f (3*n) = k) : Fixed a n :=
  fun f hf => (h f hf).trans (h _ (real_follows (by decide) (by decide) a)).symm

theorem next (late : a+15 ≤ 3*n) (l : Fixed a (n-5)) (r : Fixed a (n-1)) : Fixed a n := by
  intro f hf
  rw [hf _ late,real_follows (by decide) (by decide) a _ late,
    show 3*n-15 = 3*(n-5) by omega,show 3*n-3 = 3*(n-1) by omega,l f hf,r f hf]

end IMark.Long.SixWaves.Sharp
