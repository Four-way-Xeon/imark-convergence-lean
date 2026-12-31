import IMark.Research.Sample30Bridge
import IMark.Research.RankLift
import IMark.Research.PredecessorBounds

/-!
# Pointwise convergence from one residue modulo thirty

For the game with subtractions 2 and 3, either of the two progressions
30n+17 and 30n+23 suffices. On each progression, arbitrarily late
winning heaps are equivalent to pointwise convergence. The witnesses
in the two progressions can be taken from the same group of samples.
The search intervals below depend only on the starting index.

These tests concern a common settling time at each fixed starting
heap. They do not assert one bound independent of that heap.
-/

namespace IMark.Long.Sample30

open Neighbours23 (Z)
open Waves23 (L R)
open Rank

variable {b h m n : Nat}

/-- Left exceptions can occur only in residues 0 and 1 modulo six
once the conditional tail description applies. -/
theorem left_sparse (law : Rays.Law b) (hm : 2*b ≤ m) (hit : L (5*m)) :
    m%6 = 0 ∨ m%6 = 1 := by
  have he : Rays.event (m/2) := by
    by_cases e : 2 ∣ m
    · unfold Rays.event
      rwa [show 10*(m/2) = 5*m by omega]
    apply ((law.odd (m/2) (by omega)).mp _).1
    rwa [show 10*(m/2)+5 = 5*m by omega]
  have := ((law.even (m/2) (by omega)).mp he).1
  omega

/-- On the failure branch each of the two samples is eventually losing. -/
theorem forced (law : Rays.Law b) (hn : b ≤ n) (hh : h = 17 ∨ h = 23) :
    Z (30*n+h) := by
  rcases hh with rfl|rfl
  · rw [show 30*n+17 = 5*(6*n+3)+2 by omega]
    apply (law.two _ (by omega)).mpr
    refine ⟨?_,fun e => by omega,fun e => by omega⟩
    intro hl
    have := left_sparse law (by omega) hl
    omega
  · rw [show 30*n+23 = 5*(6*n+4)+3 by omega]
    apply (law.three _ (by omega)).mpr
    refine ⟨?_,fun e => by omega,fun e => by omega⟩
    intro hr
    have hl := ((law.right _ (by omega)).mp hr).2
    have := left_sparse law (by omega) hl
    omega

/-- A group can always be found within this explicit multiplicative
range of group indices. -/
theorem both (hp : Pointwise 2 3) (A : Nat) (ha : 8 ≤ A) :
    ∃ k, A ≤ k ∧ k ≤ 24*A+3 ∧ Found 17 k ∧ Found 23 k := by
  have hz := Phase23.pointwise_iff.mp hp (180*A)
  obtain ⟨m,lo,hi,⟨r,rfl⟩,z⟩ := (Predecessor.window23 _).mp hz
  refine ⟨r/36,by omega,by omega,at_center (Or.inl rfl) (by omega) z,
    at_center (Or.inr rfl) (by omega) z⟩

/-- The bound refers to the index in the chosen progression. -/
def last (h N : Nat) :=
  (if h = 17 then 12 else 54) * (24 * max 8 ((N+2)/2) + 4)

theorem next (hh : h = 17 ∨ h = 23) (hp : Pointwise 2 3) (N : Nat) :
    ∃ n, N ≤ n ∧ n ≤ last h N ∧ ¬ Z (30*n+h) := by
  let A := max 8 ((N+2)/2)
  obtain ⟨k,lo,hi,l,r⟩ := both hp A (by unfold A; omega)
  have f : Found h k := by rcases hh with rfl|rfl <;> assumption
  obtain ⟨a,ha,j,hj,e⟩ := f
  have lim : 2 ≤ a ∧ a ≤ if h = 17 then 12 else 54 := by
    rcases hh with rfl|rfl <;> simp [scales] at ha ⊢ <;> omega
  have low := Nat.mul_le_mul lim.1 lo
  have high := Nat.mul_le_mul_right (k+1) lim.2
  rw [Nat.mul_add, Nat.mul_one] at high
  refine ⟨a*k+j-1,by unfold A at low; omega,?_,e⟩
  unfold last
  unfold A at hi
  rcases hh with rfl|rfl <;> simp at high ⊢ <;> omega

/-- A single residue test, in either of the two forms. -/
theorem pointwise_iff (hh : h = 17 ∨ h = 23) :
    Pointwise 2 3 ↔ ∀ N, ∃ n, N ≤ n ∧ ¬ Z (30*n+h) := by
  constructor
  · intro hp N
    obtain ⟨n,lo,_,e⟩ := next hh hp N
    exact ⟨n,lo,e⟩
  · intro many
    apply Classical.byContradiction
    intro no
    obtain ⟨b,law⟩ := Phase23.failure_iff_rays.mp no
    obtain ⟨n,lo,hz⟩ := many b
    exact hz (forced law lo hh)

theorem pointwise_iff_bounded (hh : h = 17 ∨ h = 23) :
    Pointwise 2 3 ↔ ∀ N, ∃ n, N ≤ n ∧ n ≤ last h N ∧ ¬ Z (30*n+h) := by
  refine ⟨next hh, fun e => (pointwise_iff hh).mpr ?_⟩
  intro N
  obtain ⟨n,lo,_,hz⟩ := e N
  exact ⟨n,lo,hz⟩

theorem pointwise_iff_17 :
    Pointwise 2 3 ↔ ∀ N, ∃ n, N ≤ n ∧ value 2 3 (30*n+17) ≠ 0 :=
  pointwise_iff (.inl rfl)

theorem pointwise_iff_23 :
    Pointwise 2 3 ↔ ∀ N, ∃ n, N ≤ n ∧ value 2 3 (30*n+23) ≠ 0 :=
  pointwise_iff (.inr rfl)

end IMark.Long.Sample30
