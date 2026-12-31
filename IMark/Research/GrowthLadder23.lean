import IMark.Research.GrowthLadder

/-!
# A one-dimensional criterion for the second starred game

The two heaps immediately next to 6^j x are the only samples needed.
If both are winning at every point of arbitrarily long such chains,
weights are unbounded. Conversely, unbounded weights yield even chains
of adjacent losing pairs at offsets +2,+3.

The interpolation is a direct argument about legal moves. It does not
use a search certificate.
-/

namespace IMark.Long.GrowthLadder23

open Tracks GrowthLadder GrowthSquare Complexity

variable {m n x i j N c : Nat}

def Left (n : Nat) := value 2 3 (n-3) = 0 ∧ value 2 3 (n-2) = 0
def Right (n : Nat) := value 2 3 (n+2) = 0 ∧ value 2 3 (n+3) = 0
def Quiet (n : Nat) := value 2 3 (n-1) ≠ 0 ∧ value 2 3 (n+1) ≠ 0

theorem win (hn : 3 ≤ n) (res : n%6 = 1 ∨ n%6 = 5) (w : value 2 3 n ≠ 0) :
    value 2 3 (n-2) = 0 ∨ value 2 3 (n-3) = 0 := by
  apply Classical.byContradiction
  intro miss
  apply w
  apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) hn).mpr
  refine ⟨fun h => miss (.inr h),fun h => miss (.inl h),?_⟩
  intro gate
  have := gate_cases gate
  omega

theorem Right.quiet (hn : 6 ≤ n) (h : Right n) : Quiet n := by
  have l := sub_v_ne (by decide : 0 < 3) (by omega) h.1
  have r := sub_u_ne (by decide : 0 < 2) (by omega) h.2
  rw [show n+2-3 = n-1 by omega] at l
  rw [show n+3-2 = n+1 by omega] at r
  exact ⟨l,r⟩

theorem Left.quiet (hn : 3 ≤ n) (h : Left n) : Quiet n := by
  have l := add_u_ne (by decide : 0 < 2) h.1
  have r := add_v_ne (by decide : 0 < 3) h.2
  rw [show n-3+2 = n-1 by omega] at l
  rw [show n-2+3 = n+1 by omega] at r
  exact ⟨l,r⟩

theorem Quiet.left (hn : 6 ≤ n) (hd : 6 ∣ n) (h : Quiet n) : Left n := by
  have a := win (by omega) (by omega) h.2
  rw [show n+1-2 = n-1 by omega,show n+1-3 = n-2 by omega] at a
  have second := a.resolve_left h.1
  have ne := sub_u_ne (by decide : 0 < 2) (by omega) second
  have b := win (by omega) (by omega) h.1
  rw [show n-1-3 = n-2-2 by omega,show n-1-2 = n-3 by omega] at b
  exact ⟨b.resolve_right ne,second⟩

/-- The heap 2m-1 has no division move. One subtraction option
is ruled out by the zero at m-2, forcing the zero at 2m-3. -/
theorem interpolate_of_win (hm : 3 ≤ m) (hd : 3 ∣ m) (a : Left m)
    (w : value 2 3 (2*m-1) ≠ 0) : Left (2*m) := by
  have block : value 2 3 (2*m-4) ≠ 0 := by
    intro z
    apply quotient_ne (.inl rfl) (by omega) _ a.2
    rwa [show 2*(m-2) = 2*m-4 by omega]
  have forced := win (by omega) (by omega) w
  rw [show 2*m-1-2 = 2*m-3 by omega,show 2*m-1-3 = 2*m-4 by omega] at forced
  have first := forced.resolve_right block
  refine ⟨first,(real_zero_iff (by decide) (by decide) (by omega)).mpr ⟨?_,?_,?_⟩⟩
  · rw [show 2*m-2-3 = 2*m-3-2 by omega]
    exact sub_u_ne (by decide) (by omega) first
  · rwa [show 2*m-2-2 = 2*m-4 by omega]
  intro gate
  rcases gate_cases gate with ⟨_,z⟩|⟨d,_⟩
  · rw [show (2*m-2)/2 = m-3+2 by omega] at z
    exact add_u_ne (by decide) a.1 z
  omega

/-- The zero at 6m-3 excludes a zero at 2m-1 by division by three. -/
theorem interpolate (hm : 3 ≤ m) (hd : 3 ∣ m) (a : Left m) (b : Left (6*m)) :
    Left (2*m) := by
  apply interpolate_of_win hm hd a
  apply quotient_ne (.inr rfl) (by omega)
  rw [show 3*(2*m-1) = 6*m-3 by omega]
  exact b.1

theorem rule : Rule 2 3 Left := by
  refine ⟨?_,fun _ => interpolate⟩
  intro n hn _ h z
  exact sub_u_ne (by decide) (by omega) z h.2

theorem quiet_to_left (hx : 0 < x) (h : Run Quiet x (N+1)) : Run Left (6*x) N := by
  intro j hj
  have q := h.shift j hj
  have e : 6^j*(6*x) = 6*(6^j*x) := by ac_rfl
  have p : 0 < 6^j*x := Nat.mul_pos (Nat.pow_pos (by decide)) hx
  exact q.left (by omega) (by omega)

theorem right_of_weight (h : OffsetGrid.Unbounded 2 3) : Arbitrary Right := by
  intro N
  obtain ⟨x,hx,f⟩ := ordinary_square (u := 2) (v := 3) (.inr ⟨rfl,rfl⟩) h N 3 0
  refine ⟨x,hx,?_⟩
  intro j hj
  have o := f j j (by omega) (by omega)
  unfold place at o
  rw [← Nat.mul_pow] at o
  exact ⟨(o 2 (by decide)).mpr (by decide),(o 3 (by decide)).mpr (by decide)⟩

theorem right_quiet (h : Arbitrary Right) : Arbitrary Quiet := by
  intro N
  obtain ⟨x,hx,r⟩ := h (N+1)
  refine ⟨6*x,by omega,?_⟩
  intro j hj
  exact (r.shift j hj).quiet (Nat.le_trans (by omega : 6 ≤ 6*x)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))))

theorem quiet_left (h : Arbitrary Quiet) : Arbitrary Left := by
  intro N
  obtain ⟨x,hx,r⟩ := h (N+1)
  exact ⟨6*x,by omega,quiet_to_left hx r⟩

theorem left_iff : Arbitrary Left ↔ OffsetGrid.Unbounded 2 3 :=
  ⟨rule.unbounded,fun h => quiet_left (right_quiet (right_of_weight h))⟩

theorem quiet_iff : Arbitrary Quiet ↔ OffsetGrid.Unbounded 2 3 :=
  ⟨fun h => rule.unbounded (quiet_left h),fun h => right_quiet (right_of_weight h)⟩

theorem right_iff : Arbitrary Right ↔ OffsetGrid.Unbounded 2 3 :=
  ⟨fun h => quiet_iff.mp (right_quiet h),right_of_weight⟩

/-- A chain with i+j+2 sampled vertices gives this explicit lower
bound. The indices i and j can be optimized independently. -/
theorem lower (hx : 0 < x) (h : Run Quiet x (i+j+1)) (bound : PaperBound 2 3 c) :
    5*((3*min (2^i) (3^j)-2)/2)+3 ≤ c :=
  rule.lower (.inr ⟨rfl,rfl⟩) (by omega) (by omega)
    (quiet_to_left hx h) (Nat.le_refl _) bound

theorem consequences (h : Arbitrary Quiet) :
    (¬ ∃ c, PaperBound 2 3 c) ∧ (∀ W, W^2 ≤ 540^2 * factorCount 2 3 W) ∧
      ∀ b, 1 < b → ¬ Automatic b (value 2 3) :=
  GrowthWeight.unbounded_consequences (.inr ⟨rfl,rfl⟩) (quiet_iff.mp h)

end IMark.Long.GrowthLadder23
