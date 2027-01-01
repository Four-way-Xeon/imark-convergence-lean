import IMark.Research.Mirror17Book
import IMark.Research.Mirror17Model
import IMark.Research.Transfer14Tail
import IMark.Research.PredecessorBounds
import IMark.Research.Sample30

/-!
# The same progression detects pointwise convergence in both games

For subtractions 1 and 4 it is enough to see arbitrarily late losing
heaps congruent to 17 modulo 30. For subtractions 2 and 3, on this
same progression one must see arbitrarily late winning heaps. The
indices in the two statements need not be the same.
-/

namespace IMark.Long.Mirror17

open Rank

variable {m n : Nat}

theorem at_end (hm : 720 ≤ m) (ending : Ending m) : Found (m/36) := by
  have run : ∃ k, k < 36 ∧ Ending (36*(m/36)+k) :=
    ⟨m%36,by omega,by rwa [show 36*(m/36)+m%36 = m by omega]⟩
  apply Classical.byContradiction
  intro miss
  let w : Witness := ⟨m/36,by omega,run,miss⟩
  exact impossible (f := w.env) w.models

/-- The next run end lies strictly before the doubled index. -/
theorem find_end (hm : 0 < m) (hit : Z (5*m)) :
    ∃ r, m ≤ r ∧ r < 2*m ∧ Ending r := by
  apply Classical.byContradiction
  intro no
  have run (j : Nat) (hj : j ≤ m) : Z (5*(m+j)) := by
    induction j with
    | zero => exact hit
    | succ j ih =>
      have prev := ih (by omega)
      rw [show 5*(m+(j+1)) = 5*(m+j)+5 by omega]
      exact Classical.byContradiction fun bad => no ⟨m+j,by omega,by omega,prev,bad⟩
  apply Tracks.quotient_ne (d := 2) (.inl rfl) (by omega) _ hit
  rw [show 2*(5*m) = 5*(m+m) by omega]
  exact run m (Nat.le_refl _)

theorem from_center (hm : 720 ≤ m) (hit : Z (5*m)) :
    ∃ n, 3*(m/36)-3 ≤ n ∧ n ≤ 144*(2*m/36+1)+2 ∧ Z (30*n+17) := by
  obtain ⟨r,lo,hi,e⟩ := find_end (by omega) hit
  obtain ⟨a,ha,j,hj,z⟩ := at_end (by omega) e
  have bound : 3 ≤ a ∧ a ≤ 144 := by simp [multipliers] at ha; omega
  have left := Nat.mul_le_mul_right (r/36) bound.1
  have right := Nat.mul_le_mul_right (r/36+1) bound.2
  rw [Nat.mul_add a,Nat.mul_one] at right
  exact ⟨_,by omega,by omega,z⟩

def last_index (N : Nat) := 144*(216*max 20 ((N+5)/3)+5)+2

theorem next (hp : Pointwise 1 4) (N : Nat) :
    ∃ n, N ≤ n ∧ n ≤ last_index N ∧ Z (30*n+17) := by
  let A := max 20 ((N+5)/3)
  have hz := Phase14.pointwise_iff.mp hp (180*A)
  obtain ⟨m,lo,hi,⟨r,rfl⟩,z⟩ := (Predecessor.window14 _).mp hz
  unfold A at lo hi
  obtain ⟨n,l,u,e⟩ := from_center (by omega) z
  exact ⟨n,by omega,by unfold last_index; omega,e⟩

/-- The whole mirror class, with no restriction on the block number. -/
theorem mirror_iff :
    Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ Z (5*n+2) := by
  constructor
  · intro hp N
    obtain ⟨n,lo,_,e⟩ := next hp N
    refine ⟨6*n+3,by omega,?_⟩
    rwa [show 5*(6*n+3)+2 = 30*n+17 by omega]
  · intro many
    apply Classical.byContradiction
    intro no
    obtain ⟨b,law⟩ := Phase14.Tail.failure_iff.mp no
    obtain ⟨n,lo,hz⟩ := many b
    exact law.right_off n lo hz

theorem pointwise_iff_17 :
    Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ value 1 4 (30*n+17) = 0 := by
  constructor
  · intro hp N
    obtain ⟨n,lo,_,e⟩ := next hp N
    exact ⟨n,lo,e⟩
  · intro many
    apply mirror_iff.mpr
    intro N
    obtain ⟨n,lo,e⟩ := many N
    exact ⟨6*n+3,by omega,by rwa [show 5*(6*n+3)+2 = 30*n+17 by omega]⟩

theorem pointwise_iff_bounded :
    Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ n ≤ last_index N ∧ Z (30*n+17) := by
  refine ⟨next,fun e => pointwise_iff_17.mpr ?_⟩
  intro N
  obtain ⟨n,lo,_,z⟩ := e N
  exact ⟨n,lo,z⟩

theorem common_progression :
    (Pointwise 1 4 ↔ ∀ N, ∃ n, N ≤ n ∧ value 1 4 (30*n+17) = 0) ∧
    (Pointwise 2 3 ↔ ∀ N, ∃ n, N ≤ n ∧ value 2 3 (30*n+17) ≠ 0) :=
  ⟨pointwise_iff_17, Sample30.pointwise_iff_17⟩

end IMark.Long.Mirror17
