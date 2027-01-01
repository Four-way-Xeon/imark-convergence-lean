import IMark.Research.Baseline17
import IMark.Research.Mirror17

/-!
# The same adjacent-change criterion for both starred games

Inspect only the losing-status bit at heaps 30*n+17. Pointwise
convergence is equivalent to arbitrarily late changes between
consecutive samples. Each starting index admits an explicit search
interval. A single constant interval reaching its prescribed endpoint
therefore disproves pointwise convergence.

This criterion does not decide whether all of the tests pass.
-/

namespace IMark.Long.Common17

open Rank

variable {u v N : Nat}

def Bit (u v n : Nat) : Prop := value u v (30*n+17) = 0

def Change (u v n : Nat) : Prop := ¬ (Bit u v n ↔ Bit u v (n+1))

/-- Inclusive right endpoint for the samples, exclusive for changes. -/
def horizon (u N : Nat) :=
  if u = 1 then Mirror17.last_index N else 7776*(N+8)+5

theorem both (g : Star u v) (hp : Pointwise u v) (N : Nat) :
    (∃ n, N ≤ n ∧ n ≤ horizon u N ∧ Bit u v n) ∧
    (∃ n, N ≤ n ∧ n ≤ horizon u N ∧ ¬ Bit u v n) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨i,l,r,z⟩ := Mirror17.next hp N
    obtain ⟨j,a,b,w,_⟩ := Baseline17.cover (u := 1) (.inl rfl) N
    change j ≤ 72*(N+8)+2 at b
    change ¬ Bit 1 4 j at w
    exact ⟨⟨i,l,r,z⟩,⟨j,a,by change j ≤ Mirror17.last_index N; unfold Mirror17.last_index; omega,w⟩⟩
  · obtain ⟨i,l,r,z⟩ := Baseline17.cover (u := 2) (.inr rfl) N
    obtain ⟨j,a,b,w⟩ := Sample30.next (.inl rfl) hp N
    change j ≤ 12*(24*max 8 ((N+2)/2)+4) at b
    exact ⟨⟨i,l,r,z.1⟩,⟨j,a,by change j ≤ 7776*(N+8)+5; omega,w⟩⟩

theorem next_change (g : Star u v) (hp : Pointwise u v) (N : Nat) :
    ∃ n, N ≤ n ∧ n < horizon u N ∧ Change u v n := by
  apply Classical.byContradiction
  intro miss
  have steady (k : Nat) (lo : N ≤ k) (hi : k ≤ horizon u N) :
      Bit u v N ↔ Bit u v k := by
    induction k with
    | zero => rw [show N = 0 by omega]
    | succ k ih =>
      by_cases h : N = k+1
      · rw [h]
      refine (ih (by omega) (by omega)).trans ?_
      exact Classical.byContradiction fun ne => miss ⟨k,by omega,by omega,ne⟩
  obtain ⟨⟨i,l,r,z⟩,⟨j,a,b,w⟩⟩ := both g hp N
  exact w ((steady j a b).mp ((steady i l r).mpr z))

/-- The only possible constant tail is winning for subtractions 1,4
and losing for subtractions 2,3. -/
theorem failure_iff (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ N, ∀ n, N ≤ n → (Bit u v n ↔ u = 2) := by
  constructor
  · intro no
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨b,law⟩ := Phase14.Tail.failure_iff.mp no
      refine ⟨b,fun n hn => iff_of_false ?_ (by decide)⟩
      unfold Bit
      rw [show 30*n+17 = 5*(6*n+3)+2 by omega]
      exact law.right_off _ (by omega)
    · obtain ⟨b,law⟩ := Phase23.failure_iff_rays.mp no
      exact ⟨b,fun n hn => iff_of_true (Sample30.forced law hn (Or.inl rfl)) rfl⟩
  · rintro ⟨N,e⟩ hp
    obtain ⟨n,lo,_,change⟩ := next_change g hp N
    exact change ((e n lo).trans (e (n+1) (by omega)).symm)

theorem pointwise_iff (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ n, N ≤ n ∧ Change u v n := by
  constructor
  · intro hp N
    obtain ⟨n,lo,_,change⟩ := next_change g hp N
    exact ⟨n,lo,change⟩
  · intro many
    apply Classical.byContradiction
    intro no
    obtain ⟨N,e⟩ := (failure_iff g).mp no
    obtain ⟨n,lo,change⟩ := many N
    exact change ((e n lo).trans (e (n+1) (by omega)).symm)

theorem pointwise_iff_bounded (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ n, N ≤ n ∧ n < horizon u N ∧ Change u v n := by
  refine ⟨next_change g,fun h => (pointwise_iff g).mpr ?_⟩
  intro N
  obtain ⟨n,lo,_,change⟩ := h N
  exact ⟨n,lo,change⟩

theorem failure_iff_constant (g : Star u v) :
    ¬ Pointwise u v ↔ ∃ N, ∀ n, N ≤ n → (Bit u v n ↔ Bit u v N) := by
  constructor
  · intro no
    obtain ⟨N,e⟩ := (failure_iff g).mp no
    exact ⟨N,fun n hn => (e n hn).trans (e N (Nat.le_refl _)).symm⟩
  · rintro ⟨N,e⟩ hp
    obtain ⟨n,lo,_,change⟩ := next_change g hp N
    exact change ((e n lo).trans (e (n+1) (by omega)).symm)

end IMark.Long.Common17
