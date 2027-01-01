import IMark.Research.PulseRunsProof
import IMark.Research.PulseRunsExamples

/-!
# Extremal monochromatic runs on the progression 6*n+5

In game 1,4 the exact maxima are two consecutive losing samples and
nine consecutive winning samples. In game 2,3 the exact maximum for
winning samples is six. For losing samples it is seven.
A seventh loss is equivalent to a six-loss run starting off the
ordinary residue 2 modulo 3. Every such exception must start at
340 modulo 432. A certified example starts at index 87146276884.
-/

namespace IMark.Long.Pulse.Sixth

open Check

variable {u n len k d r : Nat} {z : Bool}

theorem Run.shorten (h : Run u n len z) (le : k ≤ len) : Run u n k z :=
  fun i hi => h i (by omega)

theorem Run.shift (h : Run u n (k+1) z) : Run u (n+1) k z := by
  intro i hi
  rw [show n+1+i = n+(i+1) by omega]
  exact h _ (by omega)

private theorem exclude (h : Run u n len z) (ban : Reject ⟨u,d,r,len,z,false⟩) :
    n%d ≠ r :=
  fun eq => ban n eq ⟨h,by simp⟩

theorem no_three14 (n : Nat) : ¬ Run 1 n 3 true :=
  fun h => exclude h loss14 (Nat.mod_one _)

theorem no_ten14 (n : Nat) : ¬ Run 1 n 10 false := by
  intro h
  have := exclude h win14x0
  have := exclude h win14x1
  have := exclude h win14x2
  have := exclude h win14x3
  have := exclude h win14x4
  have := exclude h win14x5
  omega

theorem no_seven_wins23 (n : Nat) : ¬ Run 2 n 7 false := by
  intro h
  have := exclude h win23e
  have := exclude h win23o
  omega

/-- A six-loss run off the residue 2 modulo 3 has a compulsory extension. -/
theorem six23 (h : Run 2 n 6 true) :
    n%3 = 2 ∨ (n%432 = 340 ∧ Loss 2 (n+6)) := by
  by_cases usual : n%3 = 2
  · exact .inl usual
  right
  have a : n%12 = 4 := by
    have := exclude h ban6x3
    have := exclude h ban12x0
    have := exclude h ban12x6
    have := exclude h ban12x1
    have := exclude h ban12x7
    have := exclude h ban12x10
    omega
  have b : n%36 = 16 := by
    have := exclude h ban36x4
    have := exclude h ban36x28
    omega
  have c : n%72 = 52 := by
    have := exclude h ban72x16
    omega
  have e : n%216 = 124 := by
    have := exclude h ban216x52
    have := exclude h ban216x196
    omega
  have t : n%432 = 340 := by
    have := exclude h ban432x124
    omega
  exact ⟨t,Classical.byContradiction fun no => extend n t ⟨h,fun _ => no⟩⟩

theorem seven23_iff (n : Nat) :
    Run 2 n 7 true ↔ Run 2 n 6 true ∧ n%3 ≠ 2 := by
  constructor
  · intro h
    refine ⟨h.shorten (by decide),?_⟩
    have := six23 h.shift
    omega
  rintro ⟨h,off⟩ i hi
  obtain ⟨_,last⟩ := (six23 h).resolve_left off
  by_cases small : i < 6
  · exact h i small
  rw [show i = 6 by omega]
  exact iff_of_true last rfl

theorem seven23_residue (h : Run 2 n 7 true) : n%432 = 340 := by
  obtain ⟨six,off⟩ := (seven23_iff n).mp h
  exact ((six23 six).resolve_left off).1

theorem no_eight23 (n : Nat) : ¬ Run 2 n 8 true := by
  intro h
  have first := seven23_residue (h.shorten (by decide))
  have second := seven23_residue h.shift
  omega

theorem attained14 (k : Nat) (loss : Bool) :
    (∃ n, Run 1 n k loss) ↔ k ≤ (if loss then 2 else 9) := by
  cases loss
  · constructor
    · rintro ⟨n,h⟩
      change k ≤ 9
      exact Nat.le_of_not_gt (fun gt => no_ten14 n (h.shorten gt))
    exact fun le => ⟨_,Examples.win14.shorten le⟩
  constructor
  · rintro ⟨n,h⟩
    change k ≤ 2
    exact Nat.le_of_not_gt (fun gt => no_three14 n (h.shorten gt))
  exact fun le => ⟨_,Examples.loss14.shorten le⟩

theorem attained23_wins (k : Nat) : (∃ n, Run 2 n k false) ↔ k ≤ 6 := by
  constructor
  · rintro ⟨n,h⟩
    exact Nat.le_of_not_gt (fun gt => no_seven_wins23 n (h.shorten gt))
  exact fun le => ⟨_,Examples.win23.shorten le⟩

/-- A test for an attained loss length using one residue class. -/
theorem attained23_losses (k : Nat) :
    (∃ n, Run 2 n k true) ↔
      k ≤ 6 ∨ (k = 7 ∧ ∃ t, Run 2 (432*t+340) 6 true) := by
  constructor
  · rintro ⟨n,h⟩
    have le : k ≤ 7 := Nat.le_of_not_gt (fun gt => no_eight23 n (h.shorten gt))
    by_cases small : k ≤ 6
    · exact .inl small
    have hk : k = 7 := by omega
    subst k
    have e := seven23_residue h
    refine .inr ⟨rfl,n/432,?_⟩
    rw [show 432*(n/432)+340 = n by omega]
    exact h.shorten (by decide)
  rintro (le|⟨rfl,t,h⟩)
  · exact ⟨_,Examples.loss23.shorten le⟩
  exact ⟨_,(seven23_iff _).mpr ⟨h,by omega⟩⟩

/-- Both longest runs and all shorter lengths, with no condition on the adjacent samples. -/
theorem attained23 (k : Nat) (loss : Bool) :
    (∃ n, Run 2 n k loss) ↔ k ≤ (if loss then 7 else 6) := by
  cases loss with
  | false => exact attained23_wins k
  | true =>
    change (∃ n, Run 2 n k true) ↔ k≤7
    constructor
    · rintro ⟨n,h⟩
      exact Nat.le_of_not_gt (fun gt => no_eight23 n (h.shorten gt))
    exact fun le => ⟨87146276884,Examples.seven.shorten le⟩

theorem seven_spacing {m : Nat} (h : Run 2 n 7 true) (g : Run 2 m 7 true)
    (lt : n<m) : n+432 ≤ m := by
  have := seven23_residue h
  have := seven23_residue g
  omega

end IMark.Long.Pulse.Sixth
