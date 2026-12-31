import IMark.Research.TwinSixModel
import IMark.Research.TwinSixBook14
import IMark.Research.TwinSixBook23
import IMark.Research.UnitPeriod

/-!
# Recognising a heap modulo six

When two zero words agree at starting positions incongruent modulo
six, the four-sample test identifies a five-step track. This track
has neither true zeros nor exact division moves to true zeros. Its
length grows with the length of the word, independently of the distance
between the two occurrences and without a convergence assumption.

If a uniform bound c exists, equal words of length c+311 must therefore
start in the same residue class modulo six.
-/

namespace IMark.Long.TwinSix

open Tracks Density Matching

variable {u v x y a b c k p : Nat}

theorem local_rule (g : Row u v) (hx : 200000 ≤ x) (hy : 200000 ≤ y)
    (ne : x%6 ≠ y%6)
    (same : ∀ i, i ≤ 304 → (value u v (x+i-154) = 0 ↔ value u v (y+i-154) = 0)) :
    Local u v x := by
  apply Classical.byContradiction
  intro no
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let w : Pair 1 4 := ⟨x,y,by decide,by decide,rfl,hx,hy,ne,same,no⟩
    exact impossible14 w.satisfies
  · let w : Pair 2 3 := ⟨x,y,by decide,by decide,rfl,hx,hy,ne,same,no⟩
    exact impossible23 w.satisfies

/-- No uniformity hypothesis. The same marker must advance for as
long as the two equal words provide the local windows. -/
theorem track (g : Row u v) (ha : 200000 ≤ a) (hb : 200000 ≤ b)
    (ne : a%6 ≠ b%6)
    (same : ∀ i, i < 5*k+309 → (value u v (a+i) = 0 ↔ value u v (b+i) = 0)) :
    ∃ r, r < 5 ∧ ∀ j, j ≤ k →
      marked u v (a+154+r+j*5) = true ∧ clears u v (a+154+r+j*5) := by
  have step (t) (ht : t ≤ 5*k+4) : Local u v (a+154+t) := by
    apply local_rule g (y := b+154+t) (by omega) (by omega) (by omega)
    intro i hi
    simpa only [show a+154+t+i-154 = a+(t+i) by omega,
      show b+154+t+i-154 = b+(t+i) by omega] using same (t+i) (by omega)
  obtain ⟨r,hr,h₀⟩ := (step 0 (by omega)).1
  refine ⟨r,hr,?_⟩
  have go (j) (hj : j ≤ k) : Local u v (a+154+r+j*5) := by
    rw [Nat.add_assoc (a+154) r]
    exact step _ (by omega)
  have mark (j) (hj : j ≤ k) : marked u v (a+154+r+j*5) = true := by
    induction j with
    | zero => simpa using h₀
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact ((go j (by omega)).2 (ih (by omega))).1
  exact fun j hj => ⟨mark j hj,((go j hj).2 (mark j hj)).2⟩

/-- Every sufficiently late word of c+311 consecutive zero indicators
determines its origin modulo six, conditional on the bound c. -/
theorem read_mod_six (g : Row u v) (hc : PaperBound u v c)
    (ha : 200000 ≤ a) (hb : 200000 ≤ b)
    (same : ∀ i, i < c+311 → (value u v (a+i) = 0 ↔ value u v (b+i) = 0)) :
    a%6 = b%6 := by
  apply Classical.byContradiction
  intro ne
  have sum : u+v = 5 := by unfold Row at g; omega
  let k := (c+u)/5
  obtain ⟨r,hr,walk⟩ := track (k := k) g ha hb ne
    (fun i hi => same i (by unfold Row at g; unfold k at hi; omega))
  have clear (j : Nat) (hj : j ≤ k) : clears u v (a+154+r+j*(u+v)) := by
    rw [sum]
    exact (walk j hj).2
  unfold Row at g
  have cut := track_bound (n := a+154+r) (k := k) (by omega) (by omega) hc
    (by omega) (fun j _ hj => (clear j hj).2) (clear k (by omega)).1
  rw [sum] at cut
  unfold k at cut
  omega

/-- The denominator is independent of the size of the odd shift p. -/
theorem defects (g : Row u v) (hc : PaperBound u v c) (ha : 200000 ≤ a)
    (hp : ¬6 ∣ p) (N : Nat) :
    N/(c+311) ≤ total (defect u v p) a N := by
  let d := defect u v p
  let W := c+311
  have one (x : Nat) (hx : a ≤ x) : 1 ≤ total d x W := by
    apply Nat.le_of_not_gt
    intro small
    have eq : x%6 = (x+p)%6 := by
      apply read_mod_six g hc (by omega) (by omega)
      intro j hj
      have cut := total_add d x j (c+310-j+1)
      have term : total d (x+j) (c+310-j+1) =
          d (x+j) + total d (x+j+1) (c+310-j) := rfl
      rw [show j+(c+310-j+1) = W by unfold W; omega,term] at cut
      have zero : d (x+j) = 0 := by omega
      unfold d defect at zero
      rw [Nat.add_right_comm x p]
      split at zero
      · assumption
      · exact (Nat.one_ne_zero zero).elim
    omega
  have many (t : Nat) : t ≤ total d a (W*t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      rw [Nat.mul_succ,total_add]
      exact Nat.add_le_add ih (one _ (by omega))
  have cut := total_add d a (W*(N/W)) (N%W)
  rw [Nat.div_add_mod] at cut
  exact Nat.le_trans (many (N/W)) (by rw [cut]; omega)

end IMark.Long.TwinSix
