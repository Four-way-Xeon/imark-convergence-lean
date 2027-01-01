import IMark.Research.ScaleChangeReverse

/-!
# Two-sided counts for centres and marked samples

The interval of centre indices is 0 ≤ x < N. The samples are numbered
1 through N as in ScaleChangeDensity. Each selected sample specifies a
short interval containing its possible sources after choosing a tag.
-/

namespace IMark.Long.ScaleChange

open Rank IMark.Ternary

variable {u v n m : Nat}

def Centre (u v x : Nat) := value u v (5*x) = 0

instance (u v : Nat) : DecidablePred (Centre u v) := fun i => by unfold Centre; infer_instance

private theorem compression {α : Type} (P Q : Nat → Prop) [DecidablePred P] [DecidablePred Q]
    (N M S W : Nat) (tags : List α) (back : α → Nat → Nat)
    (projected : ∀ x, S ≤ x → x < N → P x →
      ∃ a, a ∈ tags ∧ ∃ j, j < M ∧ Q j ∧ x ≤ back a j ∧ back a j < x+W) :
    tally P N ≤ S+tags.length*W*tally Q M := by
  let right := (List.range M).filter fun i => decide (Q i)
  let cover := List.range S ++ tags.flatMap fun a => right.flatMap fun j =>
    (List.range W).map fun i => back a j-i
  have upper : tally P N ≤ cover.length := by
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro x hx
    obtain ⟨lo,p⟩ := List.mem_filter.mp hx
    apply List.mem_append.mpr
    by_cases short : x < S
    · exact Or.inl (List.mem_range.mpr short)
    obtain ⟨a,ha,j,lt,q,l,h⟩ := projected x (by omega)
      (List.mem_range.mp lo) (of_decide_eq_true p)
    exact Or.inr (List.mem_flatMap.mpr ⟨a,ha,List.mem_flatMap.mpr
      ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr lt,decide_eq_true q⟩,
        List.mem_map.mpr ⟨back a j-x,List.mem_range.mpr (by omega),by omega⟩⟩⟩)
  have len : cover.length = S+tags.length*W*tally Q M := by
    simp only [cover,List.length_append,List.length_flatMap,List.length_map,
      List.length_range,List.map_const',List.sum_replicate_nat]
    change S+tags.length*(tally Q M*W) = _
    rw [Nat.mul_comm _ W, Nat.mul_assoc]
  rwa [len] at upper

theorem to_centres14 (N : Nat) :
    tally (Signal 1) N ≤ 156*tally (Centre 1 4) (6*N+22) := by
  rw [← Nat.zero_add (156*_)]
  apply compression _ _ N _ 0 12 (choices 1) (fun d x => (d*x+50)/6-1)
  intro i _ hi s
  obtain ⟨d,x,hd,z,l,r⟩ := reverse14 (Nat.succ_pos i) s
  have := Nat.le_mul_of_pos_left x (choice_bounds (Or.inl rfl) hd).1
  exact ⟨d,hd,x,by omega,z,by omega⟩

theorem to_centres23 (N : Nat) :
    tally (Signal 2) N ≤ 1440*tally (Centre 2 3) (6*N+119) := by
  rw [← Nat.zero_add (1440*_)]
  apply compression _ _ N _ 0 60 (choices 2) (fun d x => (d*x+241)/6-1)
  intro i _ hi s
  obtain ⟨d,x,hd,z,l,r⟩ := reverse23 (Nat.succ_pos i) s
  have := Nat.le_mul_of_pos_left x (choice_bounds (Or.inr rfl) hd).1
  exact ⟨d,hd,x,by omega,z,by omega⟩

private def anchors : List Nat := [9,18,24,36,48,72,96,144,216,288,432,864]

private def tags14 : List (Bool × Nat) :=
  Mirror17.multipliers.map (fun a => (false,a)) ++ anchors.map fun a => (true,a)

private def recover14 (tag : Bool × Nat) (i : Nat) :=
  if tag.1 then 432*((i+1)/tag.2) else 36*((i+3)/tag.2)+35

private theorem end_before (z : Centre 1 4 n) (le : n ≤ m) (last : ¬ Centre 1 4 m) :
    ∃ t, n ≤ t ∧ t < m ∧ Mirror17.Ending t := by
  induction m with
  | zero =>
    rw [show n = 0 by omega] at z
    exact (last z).elim
  | succ m ih =>
    by_cases eq : n = m+1
    · exact (last (eq ▸ z)).elim
    by_cases e : Centre 1 4 m
    · refine ⟨m,by omega,by omega,e,?_⟩
      rwa [show 5*m+5 = 5*(m+1) by omega]
    obtain ⟨t,l,r,h⟩ := ih (by omega) e
    exact ⟨t,l,by omega,h⟩

theorem from_centres14 (N : Nat) :
    tally (Centre 1 4) N ≤ 720+11836*tally (Signal 1) (4*N+1864) := by
  apply compression _ _ N _ 720 538 tags14 recover14
  intro x large lt z
  let k := (x+431)/432
  have align : x ≤ 432*k ∧ 432*k ≤ x+431 := by unfold k; omega
  by_cases top : Centre 1 4 (432*k)
  · have gate : Mirror17Anchor.Z (2160*k) := by
      rw [show 2160*k = 5*(432*k) by omega]
      exact top
    obtain ⟨a,j,mem,h⟩ := Mirror17Anchor.at_anchor (by omega) gate
    have info : 9 ≤ a ∧ a ≤ 864 ∧ j ≤ 2 ∧ a ∈ anchors := by
      have tab : ∀ q ∈ Mirror17Anchor.tests,
          9 ≤ q.1 ∧ q.1 ≤ 864 ∧ q.2 ≤ 2 ∧ q.1 ∈ anchors := by decide +kernel
      exact tab (a,j) mem
    have tag : (true,a) ∈ tags14 := List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨a,info.2.2.2,rfl⟩))
    have := Nat.le_mul_of_pos_left k (show 0 < a by omega)
    have := Nat.mul_le_mul_right k info.2.1
    let i := a*k+j-1
    have eq : i+1 = a*k+j := by unfold i; omega
    refine ⟨(true,a),tag,i,by omega,by rwa [Signal,eq],?_⟩
    have lift : (i+1)/a = k := by
      rw [eq,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (by omega),Nat.add_zero]
    change x ≤ 432*((i+1)/a) ∧ 432*((i+1)/a) < x+538
    rw [lift]
    omega
  obtain ⟨r,l,b,out⟩ := end_before z align.1 top
  obtain ⟨a,mem,j,hj,h⟩ := Mirror17.at_end (by omega) out
  have info : 3 ≤ a ∧ a ≤ 144 := by simp [Mirror17.multipliers] at mem; omega
  have tag : (false,a) ∈ tags14 := List.mem_append.mpr
    (Or.inl (List.mem_map.mpr ⟨a,mem,rfl⟩))
  have := Nat.le_mul_of_pos_left (r/36) (show 0 < a by omega)
  have := Nat.mul_le_mul_right (r/36) info.2
  let i := a*(r/36)+j-3
  have lift : (i+3)/a = r/36+j/a := by
    rw [show i+3 = a*(r/36)+j by unfold i; omega,Nat.mul_add_div (by omega)]
  have low := Nat.zero_le (j/a)
  have width : j/a < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  refine ⟨(false,a),tag,i,by unfold i; omega,(first i).mpr h,?_⟩
  change x ≤ 36*((i+3)/a)+35 ∧ 36*((i+3)/a)+35 < x+538
  rw [lift]
  omega

theorem from_centres23 (N : Nat) :
    tally (Centre 2 3) N ≤ 288+432*tally (Signal 2) (2*N+55) := by
  apply compression _ _ N _ 288 72 (Sample30.scales 23) (fun a i => 36*((i+1)/a)+35)
  intro x large lt z
  obtain ⟨a,mem,j,hj,h⟩ := Sample30.at_center (Or.inr rfl : 23 = 17 ∨ 23 = 23) large z
  have info : 2 ≤ a ∧ a ≤ 54 := by simp [Sample30.scales] at mem; omega
  have := Nat.le_mul_of_pos_left (x/36) (show 0 < a by omega)
  have := Nat.mul_le_mul_right (x/36) info.2
  let i := a*(x/36)+j-1
  have lift : (i+1)/a = x/36+j/a := by
    rw [show i+1 = a*(x/36)+j by unfold i; omega,Nat.mul_add_div (by omega)]
  have low := Nat.zero_le (j/a)
  have width : j/a < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  exact ⟨a,mem,i,by unfold i; omega,(second i).mpr h,by omega⟩

end IMark.Long.ScaleChange
