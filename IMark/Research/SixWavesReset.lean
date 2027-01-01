import IMark.Research.SixWavesUnbounded

/-!
# A common window of full values for the scaled game

On the low band of the next scale the third at the very first
position blocks every prediction. Until the end of that band a
jump is impossible. This gives true and predicted zeros on all
the even units in its interior. Four such zeros and a fifth one
at the central heap force agreement of five consecutive full values.
-/

namespace IMark.Long.SixWaves

open Tracks

variable {z n m t a : Nat} {f : Nat → Nat}

theorem Band.pred_low (h : Band z) (play : Plays t f) (early : t+14 ≤ 12*z)
    (lo : 12*z ≤ n+9) (hi : n+9 ≤ 24*z) (row : n%6 = 3) : f n ≠ 0 := by
  have := h.large
  have := h.mult
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hit
    obtain ⟨clear,old|jump⟩ := (recurrence play (by omega) (by omega) row).mp hit
    · by_cases first : n = 12*z-9
      · exact clear (by rw [show n/3 = 4*z-3 by omega]; exact h.after)
      exact ih _ (by omega) (by omega) (by omega) (by omega) old
    by_cases e : 2 ∣ (n-5)/2
    · have r := ((even_unit (by omega) e (by omega)).mp jump.2).2.1
      exact r (h.rise (by omega) (by omega) (by omega))
    exact no_odd e (by omega) jump.2

theorem Band.pred_unit (h : Band z) (play : Plays t f) (early : t+14 ≤ 12*z)
    (lo : 12*z ≤ n) (hi : n+24 ≤ 24*z) (even : 2 ∣ n) (unit : ¬3 ∣ n) : f n = 0 := by
  have := h.large
  have z₀ := h.grow.middle (m := n) (by omega) (by omega) even unit
  have x := (real.1 n (by omega)).mp z₀
  apply (play.1 n (by omega)).mpr
  refine ⟨?_,?_,x.2.2⟩
  · by_cases d : 3 ∣ n-1
    · exact h.pred_low play early (by omega) (by omega) (by omega)
    exact play.2 _ (by omega) d
  by_cases d : 3 ∣ n-5
  · exact h.pred_low play early (by omega) (by omega) (by omega)
  exact play.2 _ (by omega) d

theorem Band.centre (h : Band z) (play : Plays t f) (early : t+14 ≤ 12*z) :
    f (18*z+12) = 0 := by
  have := h.large
  have := h.mult
  apply (play.1 _ (by omega)).mpr
  refine ⟨play.2 _ (by omega) (by omega),play.2 _ (by omega) (by omega),?_,?_⟩
  · intro hit
    have q : Z (6*z+4) := by unfold Z; rwa [show 3*(6*z+4)=18*z+12 by omega]
    have l := ((even_unit (by omega) (by omega) (by omega)).mp q).1
    exact l (h.rise (by omega) (by omega) (by omega))
  intro _ hit
  have p : Z (3*z+2) := h.middle (by omega) (by omega) (by omega) (by omega)
  have w : value 3 15 (3*(3*z+2)) ≠ 0 := quotient_ne (.inr rfl) (by omega)
    (by unfold Z at hit; rwa [show 3*(3*(3*z+2)) = 3*((18*z+12)/2) by omega])
  exact w p

theorem Band.evens (h : Band z) (play : Plays t f) (early : t+14 ≤ 12*z)
    (lo : 18*z+8 ≤ n) (hi : n ≤ 18*z+16) (even : 2 ∣ n) : f n = 0 := by
  have := h.large
  by_cases e : n = 18*z+12
  · rw [e]; exact h.centre play early
  exact h.pred_unit play early (by omega) (by omega) even (by omega)

/-- The patch only fills positions before the prediction is updated.
It has no effect on the target window. -/
private def patch (a : Nat) (f : Nat → Nat) (n : Nat) : Nat :=
  if a+15 ≤ 3*n then f (3*n) else value 3 15 (3*n)

private theorem patched (hf : Follows 3 15 a f) (early : a+30 ≤ 3*t) :
    Plays t (patch a f) := by
  constructor
  · intro n hn
    unfold patch
    rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),
      scaled_update hf (by omega)]
  intro n odd unit
  unfold patch
  split
  · next h =>
    intro z
    apply ((zero_iff hf h).mp z).2.2
    exact List.mem_map.mpr ⟨n,mem_divisions.mpr
      ⟨3,by decide,by decide,by omega,by omega,by omega⟩,
      (Planes.Triple.parity (by decide) (by decide) (by decide) unit).mpr odd⟩
  exact no_odd odd unit

theorem Band.window (h : Band z) (hf : Follows 3 15 a f)
    (early : a+72 ≤ 36*z) (lo : 18*z+12 ≤ n) (hi : n ≤ 18*z+16) :
    f (3*n) = value 3 15 (3*n) := by
  have := h.large
  have plays := patched hf (t := 12*z-14) (by omega)
  have both (i : Nat) (l : 18*z+8 ≤ i) (r : i ≤ 18*z+16) (e : 2 ∣ i) :
      f (3*i) = value 3 15 (3*i) := by
    have p := h.evens plays (by omega) l r e
    rw [patch,ite_eq_left (by omega)] at p
    exact p.trans (h.evens real (by omega) l r e).symm
  by_cases e : 2 ∣ n
  · exact both _ (by omega) hi e
  rw [hf _ (by omega),real_follows (by decide) (by decide) a _ (by omega),
    show 3*n-15=3*(n-5) by omega,show 3*n-3=3*(n-1) by omega,
    both _ (by omega) (by omega) (by omega),both _ (by omega) (by omega) (by omega)]

end IMark.Long.SixWaves
