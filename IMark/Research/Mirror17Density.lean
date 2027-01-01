import IMark.Research.Mirror17
import IMark.Research.FirstGrid14

/-!
# Counting the losing samples in the first game under a uniform bound

Projected starts have bounded gaps under this hypothesis. Starts
inject into changes from a winning centre to a losing centre. Since
the initial centre is losing, there are at least as many reverse
changes in every prefix. The mirror certificate assigns each late
reverse change to a losing sample in 30*n+17. For any fixed multiplier
the sample index has at most 108 possible preimages.
-/

namespace IMark.Long.Mirror17

open IMark.Ternary

variable {m c : Nat}

def Arrival (m : Nat) := ¬ Z (5*m) ∧ Z (5*(m+1))
def Loss (n : Nat) := Z (30*n+17)

instance : DecidablePred Arrival := fun n => by unfold Arrival Z; infer_instance
instance : DecidablePred Ending := fun n => by unfold Ending Z; infer_instance
instance : DecidablePred Loss := fun n => by unfold Loss Z; infer_instance

private theorem start_count (N : Nat) :
    tally FirstGrid14.Start (5*N) ≤ tally Arrival N := by
  let starts := (List.range (5*N)).filter fun n => decide (FirstGrid14.Start n)
  let arrives := (List.range N).filter fun n => decide (Arrival n)
  have sub : starts ⊆ arrives.map (fun m => 5*(m+1)) := by
    intro n hn
    obtain ⟨lo,good⟩ := List.mem_filter.mp hn
    have : n < 5*N := List.mem_range.mp lo
    obtain ⟨big,d,z,off,_⟩ := of_decide_eq_true good
    refine List.mem_map.mpr ⟨n/5-1,?_,by omega⟩
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega),decide_eq_true ?_⟩
    unfold Arrival
    rw [show 5*(n/5-1) = n-5 by omega,show 5*(n/5-1+1) = n by omega]
    exact ⟨off,z⟩
  have unique : starts.Nodup := List.nodup_range.filter _
  have := unique.length_le_of_subset sub
  rwa [List.length_map] at this

private theorem tally_step (P : Nat → Prop) [DecidablePred P] (N : Nat) :
    tally P (N+1) = tally P N + if P N then 1 else 0 := by
  by_cases e : P N <;> simp [tally,List.range_succ,List.filter_append,e]

/-- Exact cancellation of the interior terms. -/
theorem transitions (N : Nat) :
    tally Arrival N + 1 = tally Ending N + if Z (5*N) then 1 else 0 := by
  induction N with
  | zero =>
    have z : Z 0 := by decide +kernel
    simp [tally,z]
  | succ n ih =>
    rw [tally_step,tally_step]
    have arrive : Arrival n ↔ ¬ Z (5*n) ∧ Z (5*(n+1)) := Iff.rfl
    have depart : Ending n ↔ Z (5*n) ∧ ¬ Z (5*(n+1)) := by
      unfold Ending
      rw [show 5*n+5 = 5*(n+1) by omega]
    split at ih <;> split <;> split <;> split <;> grind

private def candidates (a p : Nat) : List Nat :=
  (List.range 108).map fun i => 36*((p+3)/a)+i-72

private def cover (N : Nat) : List Nat :=
  List.range 720 ++ multipliers.flatMap fun a =>
    ((List.range N).filter fun p => decide (Loss p)).flatMap (candidates a)

private theorem cover_len (N : Nat) : (cover N).length = 720+1080*tally Loss N := by
  simp only [cover,candidates,List.length_append,List.length_flatMap,List.length_map,
    List.length_range,List.map_const',List.sum_replicate_nat]
  change 720+10*(tally Loss N*108) = _
  omega

private theorem in_cover (N : Nat) (hm : m < (N-147)/4) (he : Ending m) : m ∈ cover N := by
  apply List.mem_append.mpr
  by_cases early : m < 720
  · exact Or.inl (List.mem_range.mpr early)
  right
  obtain ⟨a,ha,j,hj,z⟩ := at_end (by omega) he
  have bound : 3 ≤ a ∧ a ≤ 144 := by simp [multipliers] at ha; omega
  let p := a*(m/36)+j-3
  have low := Nat.mul_le_mul_right (m/36) bound.1
  have high := Nat.mul_le_mul_right (m/36+1) bound.2
  rw [Nat.mul_add a,Nat.mul_one] at high
  have small : p < N := by unfold p; omega
  have eq : (p+3)/a = m/36 + j/a := by
    rw [show p+3 = a*(m/36)+j by unfold p; omega, Nat.mul_add_div (by omega)]
  have nz := Nat.zero_le (j/a)
  have size : j/a < 3 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨p,List.mem_filter.mpr
    ⟨List.mem_range.mpr small,decide_eq_true z⟩,?_⟩⟩
  unfold candidates
  exact List.mem_map.mpr ⟨m+72-36*((p+3)/a),List.mem_range.mpr (by omega),by omega⟩

theorem finite_bound (hc : PaperBound 1 4 c) (N : Nat) :
    (5*((N-147)/4))/(FirstGrid14.span c+1) ≤ 20*(720+1080*tally Loss N) := by
  let M := (N-147)/4
  have step : tally Arrival M ≤ tally Ending M := by
    have := transitions M
    split at this <;> omega
  have last : tally Ending M ≤ (cover N).length := by
    apply List.Nodup.length_le_of_subset (List.nodup_range.filter _)
    intro x hx
    obtain ⟨mem,e⟩ := List.mem_filter.mp hx
    exact in_cover N (List.mem_range.mp mem) (of_decide_eq_true e)
  rw [← cover_len]
  apply Nat.le_trans (FirstGrid14.count_lower hc (5*M))
  exact Nat.mul_le_mul_left 20 (Nat.le_trans (start_count M) (Nat.le_trans step last))

theorem density (hc : PaperBound 1 4 c) : LowerDensity Loss := by
  let W := FirstGrid14.span c+1
  have pos : 0 < W := by unfold W; omega
  refine ⟨W*36151,1,Nat.mul_pos pos (by decide),?_⟩
  intro N hn
  have init : 0 < tally Loss N := by
    have z : Loss 0 := by decide +kernel
    have member : 0 ∈ (List.range N).filter (fun p => decide (Loss p)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hn,decide_eq_true z⟩
    exact List.length_pos_of_mem member
  have base := finite_bound hc N
  have lt : 5*((N-147)/4) < (20*(720+1080*tally Loss N)+1)*W :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le base)
  have slack := Nat.mul_le_mul_left W (show 20*(720+1080*tally Loss N)+1+150 ≤
      36151*tally Loss N by omega)
  rw [Nat.mul_comm _ W] at lt
  rw [Nat.mul_add W _ 150,Nat.mul_comm W 150] at slack
  rw [Nat.mul_assoc]
  omega

end IMark.Long.Mirror17
