import IMark.Research.TernarySamples23Local
import IMark.Research.Sample30
import IMark.Research.SparseTwelveInterior

/-!
# Two paired residue tests for pointwise convergence

For either pair of offsets (12,22) and (18,23), pointwise convergence
of the {2,3} game is equivalent to arbitrarily late indices m at which
both offsets from 30m have nonzero true values. In fact the set of those
indices must have ternary interior. The single offset 18 also suffices.
-/

namespace IMark.Long.TernarySamples23

open Rank Rays Waves23 Tracks IMark.Ternary

variable {s : Bool} {b m n y : Nat}

private theorem star : Star 2 3 := .inr ⟨rfl,rfl⟩

/-- Adjacent doubling levels cannot both carry an exceptional event. -/
theorem separate (law : Law b) (hn : b ≤ n) (e : event n) : ¬ event (2*n) := by
  have r : R (5*(4*n)) := by
    apply (law.right _ (by omega)).mpr
    refine ⟨by omega,?_⟩
    rw [show 5*(4*n/2)=10*n by omega]
    exact e
  have := law.pos
  intro h
  apply sub_u_ne (by decide) (by unfold R at r;omega) r
  rw [show 5*(4*n)+1-2=10*(2*n)-1 by omega]
  exact h

/-- A missed observation at +12 requires events at m and m/8. -/
theorem twelve (law : Law b) (hm : 8*b ≤ m)
    (bad : value 2 3 (30*m+12) ≠ 0) : event m ∧ 8 ∣ m ∧ event (m/8) := by
  apply (law.odd m (by omega)).mp
  apply Classical.byContradiction
  intro notLeft
  apply bad
  rw [show 30*m+12=5*(6*m+2)+2 by omega]
  apply (law.two _ (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · intro hl
    have := Sample30.left_sparse law (by omega) hl
    omega
  · intro _ hr
    obtain ⟨hd,hl⟩ := (law.right _ (by omega)).mp hr
    have := Sample30.left_sparse law (by omega) hl
    omega
  intro _
  rwa [show 5*((6*m+2+1)/3)=10*m+5 by omega]

/-- On the classified tail every multiple of thirty meets the extra
condition in the ternary descent, including the exceptional rays. -/
theorem extra (law : Law b) (hm : 8*b ≤ m) : ThreeBridge23.Extra (30*m) := by
  by_cases hz : value 2 3 (30*m+12) = 0
  · exact .inl hz
  obtain ⟨_,hd,ev⟩ := twelve law hm hz
  right
  rw [show 30*m+22=5*(6*m+4)+2 by omega]
  apply (law.two _ (by omega)).mpr
  refine ⟨?_,?_,fun h => by omega⟩
  · intro hl
    have := Sample30.left_sparse law (by omega) hl
    omega
  intro _ hr
  have hl := ((law.right _ (by omega)).mp hr).2
  rw [show 5*((6*m+4)/2/2)=10*(3*m/4)+5 by omega] at hl
  have hh := ((law.odd _ (by omega)).mp hl).1
  have twice := ((law.even _ (by omega)).mp hh).2
  rw [show 3*m/4/3=2*(m/8) by omega] at twice
  exact separate law (by omega) ev twice

theorem eighteen (law : Law b) (hm : 8*b ≤ m) : value 2 3 (30*m+18) = 0 := by
  rw [show 30*m+18=5*(6*m+3)+3 by omega]
  apply (law.three _ (by omega)).mpr
  refine ⟨?_,?_,?_⟩
  · intro hr
    have := ((law.right _ (by omega)).mp hr).1
    omega
  · intro _ hl
    have := Sample30.left_sparse law (by omega) hl
    omega
  intro _ hr
  have := ((law.right _ (by omega)).mp hr).1
  omega

theorem excluded (s : Bool) (law : Law b) (hm : 8*b ≤ m) : ¬ Hit s m := by
  cases s
  · exact fun h => (pair_iff.mp h).1 (eighteen law hm)
  exact fun h => extra_iff.mp h (extra law hm)

theorem Picks.factor (h : Picks s m y) :
    ∃ d, 0 < d ∧ d ≤ 18 ∧ d*m ≤ y+1 ∧ y ≤ d*m+1 := by
  unfold Picks at h
  split at h
  · rcases h with e|e|e|e|e
    · exact ⟨12,by omega⟩
    · exact ⟨4,by omega⟩
    · exact ⟨18,by omega⟩
    · exact ⟨6,by omega⟩
    exact ⟨2,by omega⟩
  rcases h with e|e|e|e
  · exact ⟨18,by omega⟩
  · exact ⟨18,by omega⟩
  · exact ⟨2,by omega⟩
  exact ⟨9,by omega⟩

theorem interior (s : Bool) (pw : Pointwise 2 3) : Interior (Hit s) := by
  have dense : IMark.GrowthScale.Interior 3 (fun m => value 2 3 (60*m) = 0) :=
    Train.sixty_interior star pw
  apply dense.rational (N := 1) (D := 18) (E := 1) (by decide)
  intro x hx hit
  obtain ⟨y,hp,hy⟩ := Local.projection s hx hit
  obtain ⟨d,hd,hD,lo,hi⟩ := hp.factor
  exact ⟨d,1,y,hd,hD,by decide,by decide,hy,by omega,by omega⟩

theorem pointwise_iff (s : Bool) : Pointwise 2 3 ↔ ∀ N, ∃ m, N ≤ m ∧ Hit s m := by
  refine ⟨fun pw => Train.visits_late (interior s pw),?_⟩
  intro often
  apply Classical.byContradiction
  intro no
  obtain ⟨b,law⟩ := Phase23.failure_iff_rays.mp no
  obtain ⟨m,hm,h⟩ := often (8*b)
  exact excluded s law hm h

theorem interior_iff (s : Bool) : Pointwise 2 3 ↔ Interior (Hit s) :=
  ⟨interior s,fun h => (pointwise_iff s).mpr (Train.visits_late h)⟩

theorem pointwise_iff_extra :
    Pointwise 2 3 ↔ ∀ N, ∃ m, N ≤ m ∧ ¬ ThreeBridge23.Extra (30*m) := by
  simpa only [extra_iff] using pointwise_iff true

theorem pointwise_iff_pair :
    Pointwise 2 3 ↔ ∀ N, ∃ m, N ≤ m ∧
      value 2 3 (30*m+18) ≠ 0 ∧ value 2 3 (30*m+23) ≠ 0 := by
  simpa only [pair_iff] using pointwise_iff false

theorem pointwise_iff_eighteen :
    Pointwise 2 3 ↔ ∀ N, ∃ m, N ≤ m ∧ value 2 3 (30*m+18) ≠ 0 := by
  constructor
  · intro pw N
    obtain ⟨m,hm,h,_⟩ := pointwise_iff_pair.mp pw N
    exact ⟨m,hm,h⟩
  intro often
  apply Classical.byContradiction
  intro no
  obtain ⟨b,law⟩ := Phase23.failure_iff_rays.mp no
  obtain ⟨m,hm,h⟩ := often (8*b)
  exact h (eighteen law hm)

end IMark.Long.TernarySamples23
