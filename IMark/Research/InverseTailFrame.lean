import IMark.Research.InverseTail23
import IMark.Research.InverseQuietShift

/-!
# Testing only the frame of a square of exponents

Every mark moves at most two rows per step. Its height 2x+3y increases,
so it must exit a square of radius R within 10R+1 steps. This also bounds
the offsets needed for the test on a genuine finite game sample.
-/

namespace IMark.Long.Inverse.Tail23

open Quiet TailCheck

def Edge (R : Nat) (x y : Int) :=
  R < max x.natAbs y.natAbs ∧ max x.natAbs y.natAbs ≤ R+2

def reach (R : Nat) := 6^(10*R+1)*145

def EmptyEdge (X : Plane) (R : Nat) :=
  ∀ x y t, Edge R x y → t ≤ reach R → ¬Mark X x y t

variable {X : Plane} {R N k t n q : Nat} {i j : Int}

theorem reach_large (R : Nat) : 145 ≤ reach R :=
  Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

private theorem exit (h : Patch 2 3 X 0 0 (R+3) (reach R+45)) (mark : Mark X i j t)
    (inside : max i.natAbs j.natAbs ≤ R)
    (fuel : (5: Int)*R < 2*i+3*j+k) (cap : 6^k*t ≤ reach R) :
    ∃ x y z, Edge R x y ∧ z ≤ reach R ∧ Mark X x y z := by
  induction k generalizing i j t with
  | zero => omega
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc] at cap
    have enough := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) cap
    obtain ⟨x,y,z,dx,dy,rise,_,hi,b⟩ :=
      advance_local (h.shrink (by omega) (by omega) (by omega)) mark
    by_cases stays : max x.natAbs y.natAbs ≤ R
    · exact ih b stays (by omega) (Nat.le_trans (Nat.mul_le_mul_left _ hi) cap)
    exact ⟨x,y,z,⟨by omega,by omega⟩,by omega,b⟩

/-- Two rows on the outside of the square suffice, even in a finite sample. -/
theorem edge_local (h : Patch 2 3 X 0 0 (R+3) (reach R+45)) (empty : EmptyEdge X R)
    (inside : max i.natAbs j.natAbs + 3 ≤ R) : X i j 5 = false := by
  cases e : X i j 5
  · rfl
  have big := reach_large R
  obtain ⟨x,y,t,dx,dy,high,b⟩ :=
    begin_chain_local (h.shrink (by omega) (by omega) (by omega)) e
  have small : max x.natAbs y.natAbs ≤ R := by omega
  obtain ⟨u,v,z,edge,cap,c⟩ := exit (k := 10*R+1) h b small (by omega)
    (Nat.mul_le_mul_left _ high)
  exact (empty u v z edge cap c).elim

theorem edge_iff (h : Law 2 3 X) :
    (∀ B, ∃ R, B ≤ R ∧ EmptyEdge X R) ↔ Five X := by
  constructor
  · intro edges x y
    obtain ⟨R,lower,empty⟩ := edges (max x.natAbs y.natAbs + 3)
    exact edge_local (Patch.of_law h) empty lower
  intro quiet B
  refine ⟨B,Nat.le_refl _,?_⟩
  rintro x y t _ _ ⟨lo,r,hit⟩
  rw [left (.inr ⟨rfl,rfl⟩) h quiet (by omega : 4 ≤ t)] at hit
  rw [good_iff] at r
  unfold ordinary at hit
  have := of_decide_eq_true hit
  omega

theorem radius_le (R : Nat) : R ≤ (reach R).log2 := by
  have pos : 0 < reach R := Nat.lt_of_lt_of_le (by decide) (reach_large R)
  apply (Nat.le_log2 (by omega : reach R ≠ 0)).mpr
  have small := Nat.pow_le_pow_left (by decide : 2 ≤ 6) R
  have big := Nat.pow_le_pow_right (by decide : 0 < 6) (by omega : R ≤ 10*R+1)
  exact Nat.le_trans (Nat.le_trans small big) (Nat.le_mul_of_pos_right _ (by decide))

theorem edge_actual (hq : 0 < q) (height : 7*(reach R).log2+14 ≤ n)
    (empty : EmptyEdge (picture 2 3 n q) R) (inside : max i.natAbs j.natAbs+3 ≤ R) :
    picture 2 3 n q i j 5 = false := by
  have h := actual_patch hq (reach_large R) height
  have room := radius_le R
  exact edge_local (h.shrink (by omega) (by omega) (by omega)) empty inside

/-- The game is sampled only in rows with R < max(|x|,|y|) ≤ R+2.
The tested offsets in each row lie between 11 and reach R. -/
def Frames :=
  ∀ B, ∃ R n q, B ≤ R ∧ 7*(reach R).log2+14 ≤ n ∧ 0 < q ∧
    EmptyEdge (picture 2 3 n q) R

private theorem frames_of_standard (a : Real 2 3 (standardGrid 2)) : Frames := by
  intro R
  let T := reach R
  obtain ⟨n,q,height,hq,_,fit⟩ := a (R+2+T+7*T.log2+14)
  refine ⟨R,n,q,Nat.le_refl _,by unfold T at *; omega,hq,?_⟩
  rintro x y t ⟨_,hi⟩ le ⟨_,g,b⟩
  have atBox := fit x y t (by omega) (by omega) (by unfold T; omega)
  rw [atBox] at b
  rw [good_iff] at g
  unfold standardGrid ordinary at b
  have := of_decide_eq_true b
  omega

private theorem standard_of_frames (a : Frames) : Real 2 3 (standardGrid 2) := by
  have boxes (K : Nat) : ∃ n q, 2*K+1 ≤ n ∧ 0 < q ∧
      ∀ i j : Int, i.natAbs ≤ K → j.natAbs ≤ K → picture 2 3 n q i j 5 = false := by
    obtain ⟨R,n,q,size,height,hq,empty⟩ := a (K+3)
    have room := radius_le R
    exact ⟨n,q,by omega,hq,fun _ _ hi hj => edge_actual hq height empty (by omega)⟩
  let n := fun K => Classical.choose (boxes K)
  let q := fun K => Classical.choose (Classical.choose_spec (boxes K))
  have ok (K : Nat) : 2*K+1 ≤ n K ∧ 0 < q K ∧
      ∀ i j : Int, i.natAbs ≤ K → j.natAbs ≤ K → picture 2 3 (n K) (q K) i j 5 = false :=
    Classical.choose_spec (Classical.choose_spec (boxes K))
  let D := fun K => Sample.mk (picture 2 3 (n K) (q K)) (fun _ => false)
  obtain ⟨L,lim⟩ := compact D
  have real : Real 2 3 L.grid := by
    intro K
    obtain ⟨B,lo,h⟩ := lim K K
    obtain ⟨high,hq,_⟩ := ok B
    exact ⟨n B,q B,by omega,hq,trivial,fun x y t hx hy ht => (h x y t hx hy ht).1⟩
  have quiet : Five L.grid := by
    intro i j
    obtain ⟨B,lo,h⟩ := lim (i.natAbs+j.natAbs+5) (i.natAbs+j.natAbs)
    exact (h i j 5 (by omega) (by omega) (by omega)).1.symm.trans
      ((ok B).2.2 i j (by omega) (by omega))
  exact standard_real (.inr ⟨rfl,rfl⟩) real quiet

theorem frames_iff : Frames ↔ Real 2 3 (standardGrid 2) :=
  ⟨standard_of_frames,frames_of_standard⟩

theorem no_bound (a : Frames) : ¬∃ c, PaperBound 2 3 c :=
  Quiet.no_bound (.inr ⟨rfl,rfl⟩) (frames_iff.mp a) (five_standard (.inr ⟨rfl,rfl⟩))

/-- In a real limit, the eventual cutoff may depend on the row.
There is no uniform tail assumption, even on one fixed frame. -/
def LateFrames (X : Plane) :=
  ∀ B, ∃ R, B ≤ R ∧ ∀ x y, Edge R x y → ∃ T, ∀ t, T ≤ t → ¬Mark X x y t

private theorem source30 {Y : Plane} (a : Recenter X Y) (i j : Int) (t B : Nat) :
    ∃ m, B < m ∧ 30 ∣ m ∧ X i j (m+t) = Y i j t := by
  let K := i.natAbs+j.natAbs+t+B
  obtain ⟨n,hn,eq⟩ := a K (2*K+1)
  have hi : i.natAbs ≤ K := by unfold K; omega
  have hj : j.natAbs ≤ K := by unfold K; omega
  have big := center_size (j := j) hn (by decide : 0 < (1:Nat)) hi
  have two := center_half (q := 1) (j := j) hn hi
  have three := center_third (q := 1) (i := i) hn hj
  have five : 5 ∣ center n 1 i j := by
    unfold center
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right 5 1) _) _
  exact ⟨center n 1 i j,Nat.lt_of_le_of_lt (by unfold K; omega : B ≤ K) big,
    by omega,eq i j t hi hj (by unfold K; omega)⟩

theorem late_iff : (∃ X, Real 2 3 X ∧ LateFrames X) ↔ Frames := by
  constructor
  · rintro ⟨X,a,late⟩
    obtain ⟨Y,b,move⟩ := recenter a
    have five : Five Y := by
      apply (edge_iff (b.law (.inr ⟨rfl,rfl⟩))).mp
      intro B
      obtain ⟨R,lo,gaps⟩ := late B
      refine ⟨R,lo,?_⟩
      rintro x y t edge _ ⟨first,r,hit⟩
      obtain ⟨T,none⟩ := gaps x y edge
      obtain ⟨m,gt,d,eq⟩ := source30 move x y t T
      apply none (m+t) (by omega)
      exact ⟨by omega,by rwa [show (m+t)%30 = t%30 by omega],eq.trans hit⟩
    exact frames_iff.mpr (standard_real (.inr ⟨rfl,rfl⟩) b five)
  intro a
  refine ⟨standardGrid 2,frames_iff.mp a,?_⟩
  intro B
  refine ⟨B,Nat.le_refl _,fun _ _ _ => ⟨0,?_⟩⟩
  rintro t _ ⟨_,g,hit⟩
  rw [good_iff] at g
  unfold standardGrid ordinary at hit
  have := of_decide_eq_true hit
  omega

theorem no_bound_late (a : Real 2 3 X) (g : LateFrames X) : ¬∃ c, PaperBound 2 3 c :=
  no_bound (late_iff.mp ⟨X,a,g⟩)

end IMark.Long.Inverse.Tail23
