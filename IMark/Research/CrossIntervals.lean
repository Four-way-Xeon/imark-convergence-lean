import IMark.Research.CrossSeparation
import IMark.Research.Transfer14FrontTrain

/-!
# A relative interval dichotomy on the two ordinary residues

On the pointwise branch there are three consecutive blocks with
both ordinary positions winning, at every scale. On the other branch,
every sufficiently late interval of a fixed relative length contains
an entire losing column. The column may change with the interval.
-/

namespace IMark.Long.Cross
open Rank Tracks

variable {u v n m : Nat}

def endBlock (u N : Nat) := Stars.horizon u (5*(6*(N+1)+52))/5+3

theorem previous (g : Star u v) (z : value u v (5*(n+1)) = 0) : Both u v n := by
  unfold Star at g
  constructor
  · rw [show 5*n+u = 5*(n+1)-v by omega]
    exact sub_v_ne (by omega) (by omega) z
  rw [show 5*n+v = 5*(n+1)-u by omega]
  exact sub_u_ne (by omega) (by omega) z

theorem three_blocks (g : Star u v) (pw : Pointwise u v) (N : Nat) :
    ∃ m, N ≤ m ∧ m ≤ endBlock u N ∧ ∀ j, j < 3 → Both u v (m+j) := by
  obtain ⟨n,lo,hi,a,b⟩ := (Train.double_window g (N+1)).mp
    ((Train.pointwise_iff_double g).mp pw (N+1))
  refine ⟨n-1,by omega,by unfold endBlock; omega,?_⟩
  intro j hj
  rcases (by omega : j=0 ∨ j=1 ∨ j=2) with rfl|rfl|rfl
  · exact previous g (by rwa [show n-1+0+1=n by omega])
  · rw [show n-1+1=n by omega]
    exact (both_sample _ _).center g a
  rw [show n-1+2=n+1 by omega]
  exact (both_sample _ _).center g b

theorem both_late_iff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N ≤ m ∧ Both u v m := by
  constructor
  · intro pw N
    obtain ⟨m,lo,_,all⟩ := three_blocks g pw N
    exact ⟨m,lo,all 0 (by decide)⟩
  intro often
  apply Classical.byContradiction
  intro fail
  obtain ⟨C,_,apart⟩ := relative_gap g fail
  obtain ⟨m,lo,a,b⟩ := often (6*C+12)
  have := apart m m lo lo a b
  simp [gap] at this
  omega

/-- Sharp quantifier order for the three-block test. The same m
works for every selector and for the common winning bit. -/
theorem three_iff (g : Star u v) :
    Pointwise u v ↔
    ∀ N, ∃ m, N ≤ m ∧ m ≤ endBlock u N ∧ ∀ j, j < 3 → Both u v (m+j) := by
  refine ⟨three_blocks g,fun h => (both_late_iff g).mpr ?_⟩
  intro N
  obtain ⟨m,lo,_,all⟩ := h N
  exact ⟨m,lo,all 0 (by decide)⟩

/-- Even an adversary choosing one of the two columns at each block
cannot suppress all late wins on the pointwise branch. -/
theorem selectors_iff (g : Star u v) :
    Pointwise u v ↔ ∀ s : Nat → Bool, ∀ N, ∃ n, N ≤ n ∧ Pick u v s n := by
  rw [both_late_iff g]
  constructor
  · intro often s N
    obtain ⟨n,lo,h⟩ := often N
    exact ⟨n,lo,(pick_sample u v s).contains n h⟩
  intro all N
  obtain ⟨n,lo,z⟩ := all (fun i => decide (value u v (5*i+u) = 0)) N
  refine ⟨n,lo,?_⟩
  by_cases e : value u v (5*n+u) = 0
  · simp [Pick,e] at z
  exact ⟨e,by simpa [Pick,e] using z⟩

/-- A full column from block x through block x+x/C inclusive. -/
def Column (u v r x C : Nat) :=
  ∀ n, x ≤ n → n ≤ x+x/C → value u v (5*n+r) = 0

theorem failure_iff_columns (g : Star u v) :
    ¬ Pointwise u v ↔
    ∃ C, 0 < C ∧ ∀ x, 6*C+12 ≤ x → Column u v u x C ∨ Column u v v x C := by
  constructor
  · intro fail
    obtain ⟨C,hc,apart⟩ := relative_gap g fail
    refine ⟨C,hc,?_⟩
    intro x hx
    by_cases left : Column u v u x C
    · exact .inl left
    obtain ⟨m,bad⟩ := Classical.not_forall.mp left
    obtain ⟨lo,bad⟩ := Classical.not_imp.mp bad
    obtain ⟨hi,win⟩ := Classical.not_imp.mp bad
    right
    intro n l r
    apply Classical.byContradiction
    intro no
    have bound := apart m n (by omega) (by omega) win no
    have upper := Nat.le_trans (Nat.mul_le_mul_left C (by unfold gap; omega : gap m n ≤ x/C))
      (Nat.mul_div_le x C)
    omega
  rintro ⟨C,_,col⟩ pw
  obtain ⟨n,lo,a,b⟩ := (both_late_iff g).mp pw (6*C+12)
  exact (col _ lo).elim (fun f => a (f n (Nat.le_refl _) (Nat.le_add_right _ _)))
    (fun f => b (f n (Nat.le_refl _) (Nat.le_add_right _ _)))

/-- Equivalently the two exceptional sets can approach one another
at arbitrarily small relative distance, above any cutoff. -/
theorem close_iff (g : Star u v) :
    Pointwise u v ↔ ∀ C N, ∃ m n, N ≤ m ∧ N ≤ n ∧
      value u v (5*m+u) ≠ 0 ∧ value u v (5*n+v) ≠ 0 ∧ C*gap m n < m+n := by
  constructor
  · intro pw C N
    obtain ⟨m,lo,a,b⟩ := (both_late_iff g).mp pw (N+1)
    exact ⟨m,m,by omega,by omega,a,b,by simp [gap]; omega⟩
  intro near
  apply Classical.byContradiction
  intro fail
  obtain ⟨C,_,apart⟩ := relative_gap g fail
  obtain ⟨m,n,lo,l,a,b,close⟩ := near C (6*C+12)
  exact Nat.not_lt_of_ge (apart m n lo l a b) close

end IMark.Long.Cross
