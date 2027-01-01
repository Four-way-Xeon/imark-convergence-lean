import IMark.Research.RayDirections
import IMark.Research.OutcomeTransport
import IMark.Research.GrowthCloud

/-!
# Transporting all discrepancies in a multiplicative interval

A missing ordinary zero has a move to an extra zero. Thus both
kinds of discrepancy transport to extra zeros, with uniformly bounded
multiplicity. Partition [M,3M) into 52 short intervals and bound each
of the five possible preimage types on each piece separately.
-/

namespace IMark.Long.PhaseAverage

open Rank Density PhaseDensity GrowthCloud OutcomeLoss OutcomeLoss.Direction Tracks
open scoped Classical

variable {u v x y z A N G d p M : Nat}

noncomputable def excess (u v n : Nat) := if extra u v n then 1 else 0

theorem excess_le (u v n : Nat) : excess u v n ≤ mismatch u v n := by
  unfold excess mismatch extra
  split <;> split <;> grind

private theorem cluster {f : Nat → Nat} (cap : ∀ n, f n ≤ 1)
    (small : ∀ x y, A ≤ x → x+G ≤ y → y < A+N → 0 < f x → 0 < f y → False) :
    total f A N ≤ G := by
  induction N generalizing A with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    by_cases p : f A = 0
    · rw [total,p,Nat.zero_add]
      exact ih fun x y h l r => small x y (by omega) l (by omega)
    have bound : total f A G ≤ G*1 := upper (fun n _ _ => cap n)
    rw [Nat.mul_one] at bound
    by_cases h : N+1 ≤ G
    · exact Nat.le_trans (within f (Nat.le_refl _) (by omega)) bound
    have tail : total f (A+G) (N+1-G) ≤ (N+1-G)*0 := by
      apply upper
      intro y l r
      apply Nat.le_of_not_gt
      exact small _ y (Nat.le_refl _) l (by omega) (by omega)
    rw [Nat.mul_zero] at tail
    rw [show N+1=G+(N+1-G) by omega,total_add]
    omega

private noncomputable def fibre (y x : Nat) := if Rep x y then 1 else 0

private theorem part (y : Nat) (ha : 200000000000000000 ≤ A)
    (short : 26*(N-1) ≤ A) (hd : d=1 ∨ d=2 ∨ d=3) (hp : p ≤ 4) :
    total (fun x => fibre y (x/d-p)) A N ≤ 30000000000000 := by
  apply cluster
  · intro n; unfold fibre; split <;> omega
  intro x z l sep r e f
  have overlap : 100*(z/d-p) ≤ 104*(x/d-p) := by
    rcases hd with rfl|rfl|rfl <;> omega
  have room : x/d-p + 10000000000000 ≤ z/d-p := by
    rcases hd with rfl|rfl|rfl <;> omega
  have big : 50000000000000000 ≤ x/d-p := by
    rcases hd with rfl|rfl|rfl <;> omega
  apply distinct big (Nat.le_refl _) (by omega) (by omega) overlap room (z := y)
  · unfold fibre at e; split at e <;> first | assumption | contradiction
  · unfold fibre at f; split at f <;> first | assumption | contradiction

private theorem sheet (y : Nat) (hm : 200000000000000000 ≤ M)
    (hd : d=1 ∨ d=2 ∨ d=3) (hp : p ≤ 4) :
    total (fun x => fibre y (x/d-p)) M (2*M) ≤ 1560000000000000 := by
  let w := M/26+1
  let f x := fibre y (x/d-p)
  have many (i : Nat) : total f M (i*w) ≤ i*30000000000000 := by
    induction i with
    | zero => simp [total]
    | succ i ih =>
      rw [Nat.succ_mul i,Nat.succ_mul i,total_add]
      exact Nat.add_le_add ih (part y (by omega) (by unfold w; omega) hd hp)
  exact Nat.le_trans (within f (Nat.le_refl _) (by unfold w; omega)) (many 52)

private noncomputable def ways (u v y x : Nat) :=
  if extra u v y then
    fibre y x + fibre y (x-u) + fibre y (x-v) + fibre y (x/2) + fibre y (x/3)
  else 0

private theorem multiplicity (g : Star u v) (hm : 200000000000000000 ≤ M) (y : Nat) :
    total (ways u v y) M (2*M) ≤ 7800000000000000 * excess u v y := by
  unfold ways excess
  by_cases h : extra u v y
  · simp only [ite_eq_left h,add,Nat.mul_one]
    have a := sheet y hm (d := 1) (p := 0) (by decide) (by decide)
    have b := sheet y hm (d := 1) (p := u) (by decide) (by unfold Star at g;omega)
    have c := sheet y hm (d := 1) (p := v) (by decide) (by unfold Star at g;omega)
    have e := sheet y hm (d := 2) (p := 0) (by decide) (by decide)
    have f := sheet y hm (d := 3) (p := 0) (by decide) (by decide)
    simp only [Nat.div_one,Nat.sub_zero] at a b c e f
    change total (fibre y) M (2*M) ≤ 1560000000000000 at a
    omega
  simp only [ite_eq_right h,const,Nat.mul_zero,Nat.le_refl]

private theorem witness (g : Star u v) (hx : 200000000000000000 ≤ x)
    (bad : 0 < mismatch u v x) :
    ∃ t, start ≤ t ∧ t ≤ x ∧ extra u v t ∧
      (t=x ∨ t=x-u ∨ t=x-v ∨ t=x/2 ∨ t=x/3) := by
  have near (t : Nat) (ht : t=x ∨ t=x-u ∨ t=x-v ∨ t=x/2 ∨ t=x/3)
      (h : extra u v t) : ∃ t, start ≤ t ∧ t ≤ x ∧ extra u v t ∧
      (t=x ∨ t=x-u ∨ t=x-v ∨ t=x/2 ∨ t=x/3) := by
    refine ⟨t,?_,by omega,h,ht⟩
    unfold Star at g
    unfold start
    omega
  have fail : ¬ (value u v x = 0 ↔ Matching.Ideal u v x) := by
    unfold mismatch at bad
    split at bad <;> first | assumption | contradiction
  by_cases zero : value u v x = 0
  · exact near x (by omega) ⟨fun ideal => fail ⟨fun _ => ideal,fun _ => zero⟩,zero⟩
  have ordinary : Matching.Ideal u v x := by
    apply Classical.byContradiction
    intro h
    exact fail ⟨fun e => (zero e).elim,fun e => (h e).elim⟩
  unfold Star at g
  unfold Matching.Ideal at ordinary
  by_cases a : value u v (x-u) = 0
  · exact near (x-u) (by omega) ⟨by unfold Matching.Ideal;omega,a⟩
  by_cases b : value u v (x-v) = 0
  · exact near (x-v) (by omega) ⟨by unfold Matching.Ideal;omega,b⟩
  have hit : 0 ∈ divValues u v x := by
    apply Classical.byContradiction
    intro h
    exact zero ((real_zero_iff (by omega) (by omega) (by omega)).mpr ⟨b,a,h⟩)
  rcases gate_cases hit with ⟨d,z⟩|⟨d,z⟩
  · exact near (x/2) (by omega) ⟨by unfold Matching.Ideal; omega,z⟩
  exact near (x/3) (by omega) ⟨by unfold Matching.Ideal; omega,z⟩

private theorem propagate (g : Star u v) (hx : 200000000000000000 ≤ x) (hi : x ≤ N) :
    mismatch u v x ≤ total (fun y => ways u v y x) N (3456*N) := by
  by_cases e : mismatch u v x = 0
  · omega
  obtain ⟨t,lo,up,h,source⟩ := witness g hx (by omega)
  obtain ⟨y,w,j,l,r,hit,hw,high,low⟩ := transport g t N lo (by omega) h
  have rep : Rep t y := by
    refine ⟨0,w,j,0,by decide,by omega,?_⟩
    rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one]
    have gap := Nat.mul_le_mul_left (3^j) (show OutcomeLoss.error ≤ margin by decide)
    rw [Nat.mul_add] at high
    unfold Cascade.Near
    omega
  have one : fibre y t = 1 := by rw [fibre,ite_eq_left rep]
  refine Nat.le_trans ?_ (item (fun y => ways u v y x) l (by omega))
  have at_most : mismatch u v x ≤ 1 := by unfold mismatch; split <;> omega
  rw [ways,ite_eq_left hit]
  rcases source with e|e|e|e|e <;> rw [e] at one <;> omega

private theorem times (C A N : Nat) (f : Nat → Nat) :
    total (fun x => C*f x) A N = C*total f A N := by
  induction N generalizing A with
  | zero => simp [total]
  | succ n ih => rw [total,total.eq_2 f,Nat.mul_add,ih]

/-- Every later wide interval contains a fixed fraction of the original
discrepancies as extra zeros. The comparison is uniform in N/M. -/
theorem shell_transport (g : Star u v) (hm : 200000000000000000 ≤ M) (h : 3*M ≤ N) :
    total (mismatch u v) M (2*M) ≤ 7800000000000000 * total (excess u v) N (3456*N) := by
  refine Nat.le_trans (mono (fun x l r => propagate g (N := N) (by omega) (by omega))) ?_
  rw [swap (ways u v)]
  have m := mono (A := N) (N := 3456*N) (fun y _ _ => multiplicity g hm y)
  rw [times] at m
  exact m

end IMark.Long.PhaseAverage
