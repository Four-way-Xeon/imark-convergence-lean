import IMark.Research.RayOneInterval

/-!
# Permanent errors on a missing residue

With interval subtractions, suppose none of the divisors is congruent
to 1 modulo t. Each further missing residue supplies a fixed binary
initialization whose zero guesses disagree with the true word on that
whole class, from every sufficiently late start.
-/

namespace IMark.Driven.IntervalSteps

variable {R : Rules} {t d r a n : Nat}

theorem Interval.symmetric (h : Interval R t) : R.Symmetric t := by
  intro s mem
  obtain ⟨pos,lt⟩ := (h.steps s).mp mem
  exact ⟨fun bad => Nat.not_le_of_gt lt (Nat.le_of_dvd pos bad),
    t-s,(h.steps _).mpr ⟨by omega,by omega⟩,by rw [Nat.add_sub_of_le (by omega)];exact Nat.dvd_refl _⟩

private theorem cap {e : Nat} (D : List Nat) (m : e ∈ D) : e ≤ D.sum := by
  induction D with
  | nil => contradiction
  | cons a D ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl|h
    · omega
    have := ih h
    omega

def threshold (R : Rules) (t d : Nat) := max R.w ((R.D.sum+1)*(d*t))

theorem free (h : Interval R t) (anti : Missing R t 1) (m : Least R d)
    (miss : Missing R t r) (large : threshold R t d ≤ a) : R.Free t r a := by
  intro n late eq gate
  obtain ⟨x,mem,z⟩ := List.mem_map.mp gate
  obtain ⟨e,em,_,_,dvd,quot⟩ := mem_divisions.mp mem
  have epos := R.divs _ em
  have prod : e*x=n := by rw [← quot,Nat.mul_div_cancel' dvd]
  have big : d*t ≤ x := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < e)
    rw [prod]
    have low := Nat.mul_le_mul_right (d*t) (show e ≤ R.D.sum+1 by have := cap _ em;omega)
    unfold threshold at large
    omega
  have y : x%t=1 := by
    rcases (zeros h anti m x).mp z with ⟨_,_⟩|⟨_,_⟩ <;> omega
  rw [← prod,Nat.mul_mod,y,Nat.mul_one,Nat.mod_mod] at eq
  exact miss e em eq

theorem permanent (h : Interval R t) (anti : Missing R t 1) (m : Least R d)
    (miss : Missing R t r) (diff : r ≠ 1) (large : threshold R t d ≤ a) :
    R.Legal a (R.phase t r a) ∧
      ∀ n, a ≤ n → n%t=r → R.phase t r a n=0 ∧ R.value n ≠ 0 := by
  have ha : R.w ≤ a := Nat.le_trans (Nat.le_max_left _ _) large
  refine ⟨R.phase_legal _ _ ha,?_⟩
  intro n late eq
  refine ⟨R.phase_zero h.symmetric (free h anti m miss large) late eq,?_⟩
  have low : d*t ≤ (R.D.sum+1)*(d*t) := Nat.le_mul_of_pos_left _ (by omega)
  unfold threshold at large
  intro z
  rcases (zeros h anti m n).mp z with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem no_pointwise (h : Interval R t) (anti : Missing R t 1) (divs : R.D ≠ [])
    (miss : Missing R t r) (diff : r ≠ 1) (small : r < t) : ¬ R.Pointwise := by
  intro yes
  obtain ⟨d,m⟩ := least divs
  let a := threshold R t d
  obtain ⟨legal,wrong⟩ := permanent h anti m miss diff (a := a) (Nat.le_refl _)
  obtain ⟨b,same⟩ := yes _ _ _ legal (R.true_legal a)
  let n := r+t*(a+b)
  have ht := h.gt
  have high : a+b ≤ n := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < t))
    (Nat.le_add_left _ _)
  obtain ⟨z,live⟩ := wrong n (by omega) (by unfold n;rw [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt small])
  exact live ((same _ (by omega)).symm.trans z)

theorem no_bound (h : Interval R t) (anti : Missing R t 1) (divs : R.D ≠ [])
    (miss : Missing R t r) (diff : r ≠ 1) (small : r < t) (c : Nat) : ¬ R.PaperBound c :=
  fun yes => no_pointwise h anti divs miss diff small
    (fun a _ _ f g => ⟨a+c,fun _ => R.tail yes f g⟩)

theorem one (h : Interval R t) (ht : 3 ≤ t) (singleton : R.D=[d]) (bad : d%t ≠ 1) :
    ¬ R.Pointwise := by
  have anti : Missing R t 1 := by simp [Missing,singleton,bad]
  have divs : R.D ≠ [] := by simp [singleton]
  by_cases two : d%t=2
  · exact no_pointwise h anti divs (r := 0) (by simp [Missing,singleton,two])
      (by decide) (by omega)
  exact no_pointwise h anti divs (r := 2) (by simp [Missing,singleton,two])
    (by decide) ht

end IMark.Driven.IntervalSteps
