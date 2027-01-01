import IMark.Research.RayDirections
import IMark.Research.RayHundred14
import IMark.Research.RayHundred23
import IMark.Research.CascadeWindow

/-!
# One hundred separated exceptions on every sufficiently late shell

The directed transport theorem places the image of each certified
sample in [M,3457 M). There is room in the representative's error
budget to move the image by M / 140000. Hence even after transport
the hundred images occupy different, well-separated positions.
No convergence assumption occurs in this argument.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density Cascade Sparse.RayHundred

variable {u v i j x y z w M H k : Nat}

private theorem verified (g : Star u v) : Block u 0 100 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (join (i := 0) (a := 50) (b := 50)
      (join (i := 0) (a := 20) (b := 30)
      (join (i := 0) (a := 10) (b := 10)
      part14_0
      part14_1)
      (join (i := 20) (a := 10) (b := 20)
      part14_2
      (join (i := 30) (a := 10) (b := 10)
      part14_3
      part14_4)))
      (join (i := 50) (a := 20) (b := 30)
      (join (i := 50) (a := 10) (b := 10)
      part14_5
      part14_6)
      (join (i := 70) (a := 10) (b := 20)
      part14_7
      (join (i := 80) (a := 10) (b := 10)
      part14_8
      part14_9))))
  exact (join (i := 0) (a := 50) (b := 50)
      (join (i := 0) (a := 20) (b := 30)
      (join (i := 0) (a := 10) (b := 10)
      part23_0
      part23_1)
      (join (i := 20) (a := 10) (b := 20)
      part23_2
      (join (i := 30) (a := 10) (b := 10)
      part23_3
      part23_4)))
      (join (i := 50) (a := 20) (b := 30)
      (join (i := 50) (a := 10) (b := 10)
      part23_5
      part23_6)
      (join (i := 70) (a := 10) (b := 20)
      part23_7
      (join (i := 80) (a := 10) (b := 10)
      part23_8
      part23_9))))

/-- Adjusting the image endpoint costs at most 375350192640 in
the units of the original observation. -/
private theorem shift (hi : x ≤ 52000000000000000) (lo : 140000*H ≤ y)
    (hw : w ≤ 7) (up : 2^w*y ≤ 3^j*(x+error)) (down : 3^j*x ≤ 2^w*y + 3^j*error)
    (near : Cascade.Near y z H) : Rep x z := by
  have cap : 2^w*H ≤ 3^j*375350192640 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 140000)
    rw [Nat.mul_left_comm 140000,Nat.mul_left_comm 140000 (3^j)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ lo)
      (Nat.le_trans up (Nat.mul_le_mul_left _ (by unfold error; omega)))
  refine ⟨0,w,j,0,by decide,by omega,?_⟩
  rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one]
  have old : Cascade.Near (3^j*x) (2^w*y) (3^j*error) := by
    rw [Nat.mul_add] at up
    exact ⟨down,up⟩
  apply (old.trans (near.mul (2^w))).widen
  rw [show margin = error+375350192640 by decide,Nat.mul_add]
  omega

private def Image (u v i M H y : Nat) : Prop :=
  M ≤ y ∧ y < 3457*M ∧ extra u v y ∧
    ∃ x, Slot u i x ∧ ∀ z, Cascade.Near y z H → Rep x z

private theorem image_of_slot (g : Star u v) (hi : i < 100)
    (hm : 52000000000000000 ≤ M) (hh : 140000*H ≤ M) :
    ∃ y, Image u v i M H y := by
  obtain ⟨x,s⟩ := verified g i (by omega) (by omega)
  obtain ⟨l,r,a,b,c⟩ := s
  have he : extra u v x := by
    have eq : v = 5-u := by unfold Star at g; omega
    rw [eq]
    exact ⟨fun e => e.elim a b,c⟩
  obtain ⟨y,w,j,lo,up,hit,hw,high,low⟩ :=
    transport g x M (by unfold start; omega) (by omega) he
  exact ⟨y,lo,up,hit,x,⟨l,r,a,b,c⟩,fun _ => shift (by omega) (by omega) hw high low⟩

/-- All hundred observations survive on every shell. -/
theorem hundred_packed (g : Star u v) (hm : 52000000000000000 ≤ M)
    (hh : 140000*H ≤ M) : Packed (extra u v) M 100 H := by
  have exists_image (i) : ∃ y, i < 100 → Image u v i M H y := by
    by_cases h : i < 100
    · obtain ⟨y,b⟩ := image_of_slot g h hm hh
      exact ⟨y,fun _ => b⟩
    exact ⟨0,fun e => (h e).elim⟩
  obtain ⟨f,ok⟩ := Classical.skolem.mp exists_image
  refine ⟨f,?_,?_⟩
  · intro i hi
    obtain ⟨l,r,h,_⟩ := ok _ hi
    exact ⟨l,r,h⟩
  intro i j ij hj
  obtain ⟨_,_,_,x,⟨lx,rx,_⟩,a⟩ := ok i (by omega)
  obtain ⟨_,_,_,y,⟨ly,ry,_⟩,b⟩ := ok j hj
  apply Classical.byContradiction
  intro small
  exact distinct (Nat.le_refl _) (by omega) (by omega) (by omega) (by omega)
    (by omega) (a (f i) (by unfold Cascade.Near; omega))
    (b (f i) (by unfold Cascade.Near; omega))

end IMark.Long.OutcomeLoss.Direction
