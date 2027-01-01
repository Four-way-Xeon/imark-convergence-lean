import IMark.Research.SixWavesReset
import IMark.Research.Pointwise

/-!
# An explicit separation between pointwise and uniform convergence

For {3,15} every prediction history started at a agrees with true
play by absolute heap max(11700,9a+684). Nevertheless, the legal
all-one histories from SixWavesUnbounded retain an error for an
unbounded number of moves. Neither conclusion assumes convergence.
-/

namespace IMark.Long.SixWaves

open Tracks

variable {a n z : Nat} {f : Nat → Nat}

private theorem off (hf : Follows 3 15 a f) (late : a+63 ≤ n) (unit : ¬3 ∣ n) :
    f n = value 3 15 n := by
  have two (m : Nat) (l : a+15 ≤ m) (e : m%4 = 2) (d : ¬3 ∣ m) : f m ≠ 0 := by
    have hit := (Planes.Triple.parity (v := 15) (by decide) (by decide) (by decide)
      (show ¬3 ∣ m/2 by omega)).mpr (by omega)
    intro z
    apply ((zero_iff hf l).mp z).2.2
    exact List.mem_map.mpr ⟨m/2,mem_divisions.mpr
      ⟨2,by decide,by decide,by omega,by omega,rfl⟩,hit⟩
  have one (m : Nat) (l : a+30 ≤ m) (e : m%4 = 1) (d : ¬3 ∣ m) : f m = 0 :=
    (zero_iff hf (by omega)).mpr
      ⟨two _ (by omega) (by omega) (by omega),two _ (by omega) (by omega) (by omega),
        fun gate => by have := gate_dvd gate; omega⟩
  have even (m : Nat) (l : a+33 ≤ m) (e : 2 ∣ m) (d : ¬3 ∣ m) : f m ≠ 0 := by
    by_cases r : m%4 = 2
    · exact two m (by omega) r d
    exact fun z => ((zero_iff hf (by omega)).mp z).2.1
      (one _ (by omega) (by omega) (by omega))
  have odd (m : Nat) (l : a+48 ≤ m) (e : ¬2 ∣ m) (d : ¬3 ∣ m) :
      f m = value 3 15 m := by
    have z : f m = 0 := (zero_iff hf (by omega)).mpr
      ⟨even _ (by omega) (by omega) (by omega),even _ (by omega) (by omega) (by omega),
        fun gate => by have := gate_dvd gate; omega⟩
    exact z.trans ((Planes.Triple.parity (v := 15) (by decide) (by decide) (by decide) d).mpr e).symm
  by_cases e : 2 ∣ n
  · rw [hf n (by omega),real_follows (by decide) (by decide) a n (by omega),
      odd _ (by omega) (by omega) (by omega),odd _ (by omega) (by omega) (by omega)]
  exact odd _ (by omega) e unit

theorem Band.tail (h : Band z) (hf : Follows 3 15 a f)
    (early : a+72 ≤ 36*z) (late : 54*z+36 ≤ n) : f n = value 3 15 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases window : n < 54*z+51
    · by_cases d : 3 ∣ n
      · have eq := h.window hf early (n := n/3) (by omega) (by omega)
        rwa [show 3*(n/3) = n by omega] at eq
      exact off hf (by omega) d
    rw [hf n (by omega),real_follows (by decide) (by decide) a n (by omega),
      ih (n-15) (by omega) (by omega),ih (n-3) (by omega) (by omega)]

private theorem locate (a : Nat) :
    ∃ z, Band z ∧ a+72 ≤ 36*z ∧ 54*z+36 ≤ max 11700 (9*a+684) := by
  have search (k : Nat) (h : a+72 ≤ 36*(6^k*216)) :
      ∃ z, Band z ∧ a+72 ≤ 36*z ∧ 54*z+36 ≤ max 11700 (9*a+684) := by
    induction k with
    | zero => exact ⟨216,initial,by simpa using h,by omega⟩
    | succ k ih =>
      by_cases l : a+72 ≤ 36*(6^k*216)
      · exact ih l
      rw [Nat.pow_succ',Nat.mul_assoc] at h
      exact ⟨6*(6^k*216),(powers k).grow,h,by omega⟩
  have big : a+72 < 6^(a+72) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
  exact search (a+72) (by omega)

/-- The bound here is an absolute heap index and depends on the start. -/
theorem linear (hf : Follows 3 15 a f) (late : max 11700 (9*a+684) ≤ n) :
    f n = value 3 15 n := by
  obtain ⟨z,h,early,le⟩ := locate a
  exact h.tail hf early (by omega)

theorem pointwise : Rank.Pointwise 3 15 :=
  fun a => ⟨max 11700 (9*a+684),fun _ hf _ => linear hf⟩

theorem separation : Rank.Pointwise 3 15 ∧ ¬∃ c, PaperBound 3 15 c :=
  ⟨pointwise,fun ⟨c,hc⟩ => no_bound c hc⟩

end IMark.Long.SixWaves
