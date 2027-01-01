import IMark.Research.CommonRayExact
import IMark.Research.RayMinimum

/-!
# Charging the 100 separated witnesses to common wins

In the second game a detected event is either terminal on its
fourfold chain, or one further event on that chain is available
in the same sample's disjoint set of representatives.
-/

namespace IMark.Long.CommonRay

open OutcomeLoss OutcomeLoss.Direction Rank.Phase14 Density
open scoped Classical

variable {a b n k x i j q : Nat}

private noncomputable def charge (i : Nat) :=
  (if Rays.event i then 1 else 0) + (if RayCounts.terminal i then 1 else 0)

private theorem mass (b : Nat) : total charge b (2*b)=eventCount b+ends b := by
  suffices ∀ a n, total charge a n =
      total (fun i => if Rays.event i then 1 else 0) a n +
      total (fun i => if RayCounts.terminal i then 1 else 0) a n from this b (2*b)
  intro a n
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    unfold charge
    omega

private theorem atom (f : Nat → Nat) (l : a ≤ i) (u : i < a+n) :
    f i ≤ total f a n := by
  rw [show n=i-a+(a+n-i-1+1) by omega,total_add,Nat.add_sub_of_le l,total]
  omega

private theorem two (f : Nat → Nat) (l : a ≤ i) (lt : i < j) (u : j < a+n) :
    f i+f j ≤ total f a n := by
  rw [show n=j-a+(a+n-j) by omega,total_add,Nat.add_sub_of_le (by omega : a ≤ j)]
  exact Nat.add_le_add (atom f l (by omega)) (atom f (Nat.le_refl _) (by omega))

private theorem weight (h : Rays.Law b) (l : start ≤ x) (e : extra 2 3 x) :
    2 ≤ total (part charge x 10) b (2*b) := by
  obtain ⟨i,⟨lo,hi,ev⟩,p⟩ := detect (.inr ⟨rfl,rfl⟩) (source23 h) l e
  by_cases next : Rays.event (4*i)
  · obtain ⟨j,t,a,c,ej,eq⟩ := (h.ray (by omega)).mp next
    have ne : i ≠ j := by
      rintro rfl
      rw [Nat.mul_comm] at eq
      have u := Nat.eq_of_mul_eq_mul_left (Nat.lt_of_lt_of_le h.pos lo) eq
      by_cases big : 2 ≤ t
      · have := Nat.pow_le_pow_right (by decide : 0 < 3) big
        omega
      rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> simp at u
    have both : part charge x 10 i + part charge x 10 j ≤
        total (part charge x 10) b (2*b) := by
      rcases Nat.lt_or_gt_of_ne ne with d|d
      · exact two _ lo d (by omega)
      · rw [Nat.add_comm]
        exact two _ a d (by omega)
    apply Nat.le_trans _ both
    simp only [part,ite_eq_left p.rep,ite_eq_left (p.quad eq),charge,ite_eq_left ev,ite_eq_left ej]
    omega
  · have terminal : RayCounts.terminal i := ⟨ev,next⟩
    apply Nat.le_trans _ (atom _ lo (by omega))
    simp [part,p.rep,charge,ev,terminal]

theorem samples_bound (h : Rays.Law b) (s : Samples 2 3 k) :
    2*k ≤ eventCount b + ends b := by
  rw [← mass]
  exact s.bound 10 (fun _ => weight h)

theorem ends_le (b : Nat) : ends b ≤ eventCount b := by
  suffices ∀ a n, total (fun i => if RayCounts.terminal i then 1 else 0) a n ≤
      total (fun i => if Rays.event i then 1 else 0) a n from this b (2*b)
  intro a n
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    apply Nat.add_le_add _ (ih _)
    by_cases z : RayCounts.terminal a
    · simp [z,z.1]
    · simp [z]

theorem Rules.bound (h : Rules a b) (p : Samples 1 4 k) (s : Samples 2 3 k) :
    8*k ≤ coefficient a b ∧ (coefficient a b=8*k ∨ 8*k+3 ≤ coefficient a b) := by
  have := seeds14 p h.first
  have := samples_bound h.second s
  have := ends_le b
  unfold coefficient
  omega

theorem Exact.lower (h : Exact q) : 800 ≤ q ∧ (q=800 ∨ 803 ≤ q) := by
  obtain ⟨a,b,f⟩ := rules_iff.mp (failure_iff_exact.mpr ⟨q,h⟩)
  rw [h.unique f.has_exact]
  exact f.bound (k := 100) hundred14 hundred23

end IMark.Long.CommonRay
