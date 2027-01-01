import IMark.Research.RayTrigger
import IMark.Research.RayCluster

/-!
# Five units of deficit per separated exceptional zero

Assume a survey has less deficit than the level used for amplification.
Every losing heap outside the two ordinary residues is then followed
by a defect nearby. A region with fewer than five units of deficit has
a long gap on either side of such a heap. In those gaps one can place
ordinary five-heap windows at multiples of five.

The endpoint corrections to the sliding deficit agree at these two
windows. Hence their intervening deficit is divisible by five. It is
also positive, contradicting the assumed local budget.
-/

namespace IMark.Long.Cascade.ChargeFive

open Rank Density PhaseDensity OutcomeLoss

variable {u v M T K n a b x w k : Nat}

/-- Boundary term for the sum of overlapping five-heap windows. -/
def edgeCost (u v a : Nat) :=
  4*mark u v a + 3*mark u v (a+1) + 2*mark u v (a+2) + mark u v (a+3)

private theorem balance (g : Star u v) (a n : Nat) :
    total (deficit u v) a n + 5*count u v a n + edgeCost u v (a+n) =
      2*n + edgeCost u v a := by
  unfold count
  induction n generalizing a with
  | zero => simp [total]
  | succ n ih =>
    have fell : deficit u v a + window u v a = 2 := by
      have := (window_info g a).1
      unfold deficit
      omega
    simp only [window,count,total,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at fell
    rw [total,total,show a+(n+1) = a+1+n by omega]
    have z := ih (a+1)
    simp only [edgeCost,Nat.add_assoc,Nat.reduceAdd] at z ⊢
    omega

private theorem inside {c d : Nat} (f : Nat → Nat) (lo : a ≤ c)
    (hi : c+d ≤ a+n) : total f c d ≤ total f a n := by
  rw [show n = c-a+(d+(a+n-(c+d))) by omega,total_add,Nat.add_sub_of_le lo,total_add]
  omega

private theorem blank (f : Nat → Nat) (s a m : Nat) (low : total f a (m*s) < m) :
    ∃ c, a ≤ c ∧ c+s ≤ a+m*s ∧ total f c s = 0 := by
  induction m generalizing a with
  | zero => omega
  | succ m ih =>
    rw [Nat.succ_mul,Nat.add_comm (m*s) s,total_add] at low
    rw [Nat.succ_mul]
    by_cases h : total f a s = 0
    · exact ⟨a,Nat.le_refl _,by omega,h⟩
    obtain ⟨c,lo,hi,e⟩ := ih (a+s) (by omega)
    exact ⟨c,by omega,by omega,e⟩

/-- Under a small global budget, a nonordinary zero produces a nearby defect. -/
def Found (u v M T K : Nat) : Prop :=
  ∀ x, M ≤ x → 6*(2*x+Band.width K)+12 ≤ T → extra u v x →
    0 < total (deficit u v) x (Band.width K+12)

theorem found (g : Star u v) (hk : 1 ≤ K)
    (far : 3^K*(6*Band.width K+12) ≤ M)
    (low : total (deficit u v) M w < K) : Found u v M (M+w) K := by
  obtain ⟨L,size,cov⟩ := Band.list_of_interval g M w
  let R := L.filter fun y => decide (0 < deficit u v y)
  have small : R.length < K := Nat.lt_of_le_of_lt (List.length_filter_le _ L) (by omega)
  have survey : Band.Survey u v M (M+w) R := by
    intro y lo hi clear
    by_cases h : y ∈ L
    · have : ¬ 0 < deficit u v y := fun pos => clear
        (List.mem_filter.mpr ⟨h,decide_eq_true pos⟩)
      have := (window_info g y).1
      unfold deficit at *
      omega
    exact cov y lo hi h
  intro x lo room hit
  apply Nat.lt_of_not_ge
  intro zero
  apply Nat.not_le_of_lt small
  refine Band.amplify g survey hk lo far room hit.1 hit.2 ?_
  intro y a b member
  have z := of_decide_eq_true (List.mem_filter.mp member).2
  have t := inside (deficit u v) (d := 1) a
    (show y+1 ≤ x+(Band.width K+12) by omega)
  rw [total] at t
  omega

private theorem ordinary (g : Star u v) (ha : 5 ∣ a) (full : window u v a = 2)
    (off : ∀ i, i < 5 → ¬ extra u v (a+i)) : edgeCost u v a = 3 := by
  have bit (i : Nat) (hi : i < 5) : mark u v (a+i) ≤ 1 ∧
      (mark u v (a+i) = 1 → i = u ∨ i = v) := by
    refine ⟨by unfold mark; split <;> omega,?_⟩
    intro z
    have ok : Matching.Ideal u v (a+i) :=
      Classical.byContradiction fun no => off i hi ⟨no,mark_iff.mp z⟩
    unfold Matching.Ideal at ok
    rwa [Nat.add_mod,Nat.mod_eq_zero_of_dvd ha,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hi] at ok
  have h0 := bit 0 (by decide)
  have h1 := bit 1 (by decide)
  have h2 := bit 2 (by decide)
  have h3 := bit 3 (by decide)
  have h4 := bit 4 (by decide)
  simp only [window,count,total,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] at full
  unfold edgeCost
  simp only [Nat.add_zero] at h0
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

def span (K : Nat) := Band.width K+20
def radius (K : Nat) := 6*span K

private theorem anchor (g : Star u v) (h : Found u v M T K)
    (lo : M ≤ a) (room : 6*(2*(a+5*span K)+Band.width K)+12 ≤ T)
    (low : total (deficit u v) a (5*span K) < 5) :
    ∃ c, a ≤ c ∧ c ≤ a+5*span K ∧ 5 ∣ c ∧ edgeCost u v c = 3 := by
  obtain ⟨b,l,r,empty⟩ := blank _ _ _ _ low
  let c := b+(5-b%5)%5
  have d : 5 ∣ c := by unfold c; omega
  have reach : b ≤ c ∧ c ≤ b+4 := by unfold c; omega
  have cover : c+4+(Band.width K+12) ≤ b+span K := by unfold span;omega
  refine ⟨c,by omega,by omega,d,ordinary g d ?_ ?_⟩
  · have le := inside (deficit u v) (d := 1) reach.1
      (show c+1 ≤ b+span K by omega)
    rw [total,deficit] at le
    have := (window_info g c).1
    omega
  intro i hi bad
  have e := h (c+i) (by omega) (by omega) bad
  have le := inside (deficit u v) (c := c+i) (a := b) (n := span K)
    (by omega) (show c+i+(Band.width K+12) ≤ b+span K by omega)
  omega

theorem local_five (g : Star u v) (h : Found u v M T K) (hit : extra u v x)
    (lo : M+radius K ≤ x) (room : 6*(2*(x+radius K)+Band.width K)+12 ≤ T) :
    5 ≤ total (deficit u v) (x-radius K) (2*radius K) := by
  apply Nat.le_of_not_gt
  intro small
  have shape : radius K = 6*span K := rfl
  have first := inside (deficit u v) (c := x-radius K) (a := x-radius K)
    (d := 5*span K) (n := 2*radius K) (Nat.le_refl _) (by omega)
  have last := inside (deficit u v) (c := x+span K) (a := x-radius K)
    (d := 5*span K) (n := 2*radius K) (by omega) (by omega)
  obtain ⟨a,ha,ea,da,ca⟩ := anchor g h (by omega) (by omega) (Nat.lt_of_le_of_lt first small)
  obtain ⟨b,hb,eb,db,cb⟩ := anchor g h (by omega) (by omega) (Nat.lt_of_le_of_lt last small)
  have bal := balance g a (b-a)
  rw [Nat.add_sub_of_le (show a ≤ b by omega),ca,cb] at bal
  have upper := inside (deficit u v) (c := a) (d := b-a)
    (a := x-radius K) (n := 2*radius K) (by omega) (by omega)
  have lower := h x (by omega) (by omega) hit
  have width : Band.width K+12 ≤ span K := by unfold span;omega
  have middle := inside (deficit u v) (a := a) (n := b-a)
    (c := x) (d := Band.width K+12) (by omega) (by omega)
  omega

private theorem add_disjoint (f t : Nat → Nat) (s a k w : Nat)
    (each : ∀ i, i < k → a ≤ f i ∧ f i+s ≤ a+w ∧ 5 ≤ total t (f i) s)
    (apart : ∀ i j, i < j → j < k → f i+s ≤ f j) :
    5*k ≤ total t a w := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    obtain ⟨lo,hi,charge⟩ := each k (Nat.lt_succ_self _)
    have prev : 5*k ≤ total t a (f k-a) := by
      apply ih
      · intro i hi
        obtain ⟨l,_,p⟩ := each i (by omega)
        exact ⟨l,by have := apart i k hi (by omega); omega,p⟩
      exact fun i j lt hj => apart i j lt (by omega)
    rw [show w = f k-a+(s+(a+w-(f k+s))) by omega,total_add,Nat.add_sub_of_le lo,
      total_add,Nat.mul_succ]
    omega

/-- Ordinary stretches on either side of a sample multiply the
per-sample charge by five. -/
theorem loss (g : Star u v) (hk : 1 ≤ k)
    (far : 3^(5*k)*(6*Band.width (5*k)+12) ≤ M)
    (wide : 59048*M ≤ w)
    (pk : Packed (extra u v) (M+radius (5*k)) k (2*radius (5*k))) :
    5*k ≤ total (deficit u v) M w := by
  apply Nat.le_of_not_gt
  intro low
  have trace := found g (by omega : 1 ≤ 5*k) far low
  have scale : 243 ≤ 3^(5*k) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (show 5 ≤ 5*k by omega)
  have spare := Nat.le_trans
    (Nat.mul_le_mul_right (6*Band.width (5*k)+12) scale) far
  have rad : radius (5*k) = 6*(Band.width (5*k)+20) := rfl
  obtain ⟨f,good,sep⟩ := Direction.sorted pk
  apply Nat.not_le_of_lt low
  refine add_disjoint (fun i => f i-radius (5*k)) _ (2*radius (5*k)) _ _ _ ?_ ?_
  · intro i hi
    obtain ⟨l,h,z⟩ := good i hi
    exact ⟨by omega,by omega,local_five g trace z l (by omega)⟩
  intro i j lt hj
  have := sep i j lt hj
  have := (good i (by omega)).1
  omega

private theorem square (j : Nat) : j*j ≤ 3^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    by_cases low : j ≤ 1
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl|rfl <;> decide
    have large := Nat.mul_le_mul_right j (show 2 ≤ j by omega)
    rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
    omega

private theorem radius_le (h : 1 ≤ K) : 2*radius K ≤ 3^(2*K+5) := by
  have le := Nat.mul_le_mul_left (3^K) (square K)
  rw [← Nat.pow_add,show K+K = 2*K by omega] at le
  have big : 3 ≤ 3^(2*K) :=
    Nat.pow_le_pow_right (by decide : 0 < 3) (show 1 ≤ 2*K by omega)
  unfold radius span Band.width Band.step
  rw [← Nat.mul_assoc K K,← Nat.mul_assoc (3^K) (K*K),Nat.pow_add 3 (2*K)]
  omega

def cost (u k : Nat) := (shellCost u+10)*k+5

/-- A single late centre supplies at least five times the former
deficit at a slightly larger starting threshold. -/
theorem deficit_of_hit (g : Star u v) (hit : Trigger u v k) (hk : 1 ≤ k)
    (hm : 3^(cost u k) ≤ M) (hw : 59048*M ≤ w) :
    5*k ≤ total (deficit u v) M w := by
  have big : 2*radius (5*k)*3^(shellCost u*k) ≤ M := by
    have a := Nat.mul_le_mul_right (3^(shellCost u*k)) (radius_le (K := 5*k) (by omega))
    rw [← Nat.pow_add] at a
    unfold cost at hm
    rw [Nat.add_mul,show shellCost u*k+10*k+5 = 2*(5*k)+5+shellCost u*k by omega] at hm
    exact Nat.le_trans a hm
  have tall : 3^(5*k) ≤ 3^(shellCost u*k) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k
      (by unfold shellCost; split <;> omega))
  have shape : radius (5*k) = 6*(Band.width (5*k)+20) := rfl
  have room : 3^(5*k)*(6*Band.width (5*k)+12) ≤ M := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul (by omega) tall) big
  exact loss g hk room hw (packed_of_trigger g hit hk (by omega) (by omega))

end IMark.Long.Cascade.ChargeFive
