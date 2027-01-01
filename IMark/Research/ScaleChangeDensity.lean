import IMark.Research.ScaleChange
import IMark.Research.Mirror17Density
import IMark.Research.Sample30Density

/-!
# Counting directed changes under the two dilations

For each of the three counts below, a prefix of length N refers to
sample numbers 1 through N. A change at m uses the additional sample
numbers 2*m and 3*m. All counts concern the true game.

The inequalities between the three counts are unconditional. Only
the last lower-density statement requires a uniform convergence bound.
-/

namespace IMark.Long.ScaleChange

open IMark.Ternary

variable {u v n m c : Nat}

def Signal (u i : Nat) := Rare u (i+1)
def Leave (u i : Nat) := Drop u (i+1)
def Mismatch (u i : Nat) := Diff u (i+1)

instance (u : Nat) : DecidablePred (Signal u) := fun i => by unfold Signal; infer_instance
instance (u : Nat) : DecidablePred (Leave u) := fun i => by unfold Leave; infer_instance
instance (u : Nat) : DecidablePred (Mismatch u) := fun i => by unfold Mismatch; infer_instance

private theorem counted (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (tags : List Nat) (N M : Nat)
    (cover : ∀ i, i < N → P i → ∃ a, a ∈ tags ∧ ∃ j, j < M ∧ Q j ∧ i = (j+1)/a-1) :
    tally P N ≤ tags.length*tally Q M := by
  let left := (List.range N).filter fun i => decide (P i)
  let right := (List.range M).filter fun i => decide (Q i)
  let images := tags.flatMap fun a => right.map fun j => (j+1)/a-1
  have sub : left ⊆ images := by
    intro i hi
    obtain ⟨mem,p⟩ := List.mem_filter.mp hi
    obtain ⟨a,tag,j,lt,q,eq⟩ := cover i (List.mem_range.mp mem) (of_decide_eq_true p)
    exact List.mem_flatMap.mpr ⟨a,tag,List.mem_map.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr lt,decide_eq_true q⟩,eq.symm⟩⟩
  have nd : left.Nodup := List.nodup_range.filter _
  have size : images.length = tags.length*tally Q M := by
    simp only [images,List.length_flatMap,List.length_map,List.map_const',
      List.sum_replicate_nat]
    rfl
  rw [← size]
  exact nd.length_le_of_subset sub

theorem finite_bound (g : u = 1 ∨ u = 2) (N : Nat) :
    tally (Signal u) N ≤ 11*tally (Leave u) (144*N+1) := by
  apply counted _ _ (144::scales)
  intro i hi z
  obtain ⟨m,check,exit⟩ := detect g (Nat.succ_pos i) z
  obtain ⟨lo,up⟩ := check.bounds
  have get (a : Nat) (ha : a ∈ 144::scales) (eq : m/a = i+1) :
      ∃ a, a ∈ 144::scales ∧ ∃ j, j < 144*N+1 ∧ Leave u j ∧ i = (j+1)/a-1 := by
    refine ⟨a,ha,m-1,by omega,?_,?_⟩
    · rwa [Leave,show m-1+1 = m by omega]
    rw [show m-1+1 = m by omega,eq]
    rfl
  rcases check with e|⟨a,tag,e⟩
  · exact get 144 (by decide) (by omega)
  have pos := (show ∀ d ∈ scales, 0 < d by decide) a tag
  exact get a (List.mem_cons_of_mem _ tag) (by rw [e,Nat.mul_div_cancel_left _ pos])

private theorem choose (h : Diff u m) :
    ∃ a, a ∈ [1,2,3] ∧ Rare u (a*m) := by
  by_cases e : Rare u m
  · exact ⟨1,by decide,by simpa⟩
  by_cases f : Rare u (2*m)
  · exact ⟨2,by decide,f⟩
  by_cases l : Rare u (3*m)
  · exact ⟨3,by decide,l⟩
  unfold Rare at e f l
  unfold Diff at h
  by_cases hu : u = 1 <;> simp [hu] at e f l <;> grind

theorem mismatch_bound (u N : Nat) :
    tally (Mismatch u) N ≤ 3*tally (Signal u) (3*N) := by
  apply counted _ _ [1,2,3]
  intro i hi h
  obtain ⟨a,ha,z⟩ := choose (m := i+1) h
  have e : 1 ≤ a ∧ a ≤ 3 := by simp at ha; omega
  have := Nat.le_mul_of_pos_left (i+1) e.1
  have := Nat.mul_le_mul_right (i+1) e.2
  refine ⟨a,ha,a*(i+1)-1,by omega,?_,?_⟩
  · rwa [Signal,show a*(i+1)-1+1 = a*(i+1) by omega]
  rw [show a*(i+1)-1+1 = a*(i+1) by omega,Nat.mul_div_cancel_left _ e.1]
  rfl

private theorem mono (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ i, P i → Q i) (le : n ≤ m) : tally P n ≤ tally Q m := by
  apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
  intro i hi
  obtain ⟨mem,p⟩ := List.mem_filter.mp hi
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp mem) le),
    decide_eq_true (h i (of_decide_eq_true p))⟩

theorem leave_le (u N : Nat) :
    tally (Leave u) N ≤ tally (Signal u) N ∧ tally (Leave u) N ≤ tally (Mismatch u) N :=
  ⟨mono _ _ (fun _ e => e.1) (Nat.le_refl _),mono _ _ (fun _ e => Drop.diff e) (Nat.le_refl _)⟩

private theorem transfer (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (step : ∀ N, tally P N ≤ a*tally Q (b*N+1)) (dense : LowerDensity P) :
    LowerDensity Q := by
  obtain ⟨C,S,hc,bound⟩ := dense
  refine ⟨(b+1)*(C*a),b*max b S+1,Nat.mul_pos (by omega) (Nat.mul_pos hc ha),?_⟩
  intro M hM
  let N := (M-1)/b
  have large : max b S ≤ N := (Nat.le_div_iff_mul_le hb).mpr (by rw [Nat.mul_comm]; omega)
  have lo : b*N ≤ M-1 := Nat.mul_div_le _ _
  have hi := Nat.lt_mul_div_succ (M-1) hb
  rw [Nat.mul_succ] at hi
  have cover : M ≤ (b+1)*N := by rw [Nat.succ_mul]; unfold N at *; omega
  have limit := Nat.le_trans (step N) (Nat.mul_le_mul_left a
    (mono Q Q (fun _ z => z) (show b*N+1 ≤ M by omega)))
  rw [Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans cover (Nat.mul_le_mul_left _ (Nat.le_trans (bound N (by omega))
    (Nat.mul_le_mul_left C limit)))

theorem density_iff (g : u = 1 ∨ u = 2) :
    LowerDensity (Signal u) ↔ LowerDensity (Leave u) := by
  refine ⟨transfer _ _ 11 144 (by decide) (by decide) (finite_bound g),?_⟩
  rintro ⟨C,S,hc,e⟩
  exact ⟨C,S,hc,fun N hN => Nat.le_trans (e N hN) (Nat.mul_le_mul_left C (leave_le u N).1)⟩

theorem mismatch_iff (g : u = 1 ∨ u = 2) :
    LowerDensity (Mismatch u) ↔ LowerDensity (Leave u) := by
  constructor
  · intro h
    apply (density_iff g).mp
    refine transfer _ _ 3 3 (by decide) (by decide) (fun N => ?_) h
    exact Nat.le_trans (mismatch_bound u N) (Nat.mul_le_mul_left 3
      (mono _ _ (fun _ z => z) (Nat.le_succ _)))
  rintro ⟨C,S,hc,e⟩
  exact ⟨C,S,hc,fun N hN => Nat.le_trans (e N hN) (Nat.mul_le_mul_left C (leave_le u N).2)⟩

private theorem primary (hc : PaperBound 1 4 c) : LowerDensity (Signal 1) := by
  obtain ⟨C,S,hC,e⟩ := Mirror17.density hc
  refine ⟨C,S,hC,fun N hN => Nat.le_trans (e N hN) (Nat.mul_le_mul_left C ?_)⟩
  exact mono _ _ (fun i h => (first i).mpr h) (Nat.le_refl _)

private theorem secondary (hc : PaperBound 2 3 c) : LowerDensity (Signal 2) := by
  let Q := Sample30.gap c
  have pos : 0 < Q := by unfold Q Sample30.gap; omega
  refine ⟨36*Q,3000*Q,by omega,?_⟩
  intro N hn
  have bound := Sample30.density23 hc (N-1)
  have equal : Sample30.count 23 (N-1) = tally (Signal 2) N := by
    unfold Sample30.count Sample30.winners tally
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    congr 2
  rw [equal] at bound
  have lt : 36*((N-1)/54)-899 < (11*tally (Signal 2) N+1)*Q :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le bound)
  have hi : N ≤ 3*(36*((N-1)/54)-899) := by omega
  have nz : 0 < tally (Signal 2) N := by
    apply Classical.byContradiction
    intro zero
    rw [show tally (Signal 2) N = 0 by omega,Nat.mul_zero,Nat.zero_add,Nat.one_mul] at lt
    omega
  have slack := Nat.mul_le_mul_right Q (show 11*tally (Signal 2) N+1 ≤
      12*tally (Signal 2) N by omega)
  rw [Nat.mul_assoc 12,Nat.mul_comm (tally (Signal 2) N) Q] at slack
  rw [Nat.mul_assoc]
  omega

theorem density (g : Rank.Star u v) (hc : PaperBound u v c) : LowerDensity (Leave u) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (density_iff (.inl rfl)).mp (primary hc)
  · exact (density_iff (.inr rfl)).mp (secondary hc)

theorem no_uniform (g : Rank.Star u v) (thin : ¬ LowerDensity (Leave u)) :
    ¬ ∃ c, PaperBound u v c := fun ⟨_,hc⟩ => thin (density g hc)

end IMark.Long.ScaleChange
