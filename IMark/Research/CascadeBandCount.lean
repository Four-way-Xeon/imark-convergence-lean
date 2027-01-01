import IMark.Research.CascadeBand

/-!
# Counting defects on a bounded interval

A defect is the start of a five-heap window with fewer than two
zeros. A single defect can obstruct at most 12k residues for a walk
with k scales. With fewer than k defects, a common residue works for
every scale and every position inside the interval.
-/

namespace IMark.Long.Cascade.Band

open Rank Density PhaseDensity Change SlidingGrid

variable {u v M T n k x H a b : Nat} {L : List Nat}

def Survey (u v M T : Nat) (L : List Nat) :=
  ∀ n, M ≤ n → n < T → n ∉ L → window u v n = 2

theorem list_of_interval (g : Star u v) (a w : Nat) :
    ∃ L : List Nat, L.length ≤ total (deficit u v) a w ∧ Survey u v a (a+w) L := by
  induction w generalizing a with
  | zero => exact ⟨[],Nat.le_refl _,by intro n h e; omega⟩
  | succ w ih =>
    obtain ⟨l,hl,f⟩ := ih (a+1)
    by_cases e : window u v a = 2
    · refine ⟨l,by rw [total]; omega,?_⟩
      intro n lo hi miss
      by_cases eq : n=a
      · rwa [eq]
      exact f n (by omega) (by omega) miss
    refine ⟨a::l,?_,?_⟩
    · have lim := (window_info g a).1
      rw [List.length_cons,total,deficit]
      omega
    intro n lo hi miss
    simp only [List.mem_cons,not_or] at miss
    exact f n (by omega) (by omega) miss.2

theorem Survey.full (cov : Survey u v M T L) (lo : M ≤ n) (hi : n+12 ≤ T)
    (absent : ∀ i, n ≤ i → i < n+12 → i ∉ L) : Full u v n := by
  intro t ht
  exact cov _ (by omega) (by omega) (absent _ (by omega) (by omega))

private def forbidden (k H : Nat) (L : List Nat) : List Nat :=
  L.flatMap fun x => (List.range k).flatMap fun i =>
    (List.range 12).map fun j => (x-j)/scale k i%H

private theorem size (k H : Nat) (L : List Nat) :
    (forbidden k H L).length = L.length*(k*12) := by
  have one (x : Nat) (l : List Nat) :
      (l.flatMap fun i => (List.range 12).map fun j => (x-j)/scale k i%H).length =
        l.length*12 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  induction L with
  | nil => simp [forbidden]
  | cons a L ih =>
    unfold forbidden at *
    rw [List.flatMap_cons,List.length_append,one,List.length_range,ih,
      List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem avoid (cov : Survey u v M T L) (low : L.length*(k*12) < H) :
    ∃ t, t < H ∧ ∀ n, n%H = t → M ≤ 3^k*n → 6*(3^k*n)+12 ≤ T → Clear u v k n := by
  have pick : ∃ t, t < H ∧ t ∉ forbidden k H L := by
    apply Classical.byContradiction
    intro no
    have sub : List.range H ⊆ forbidden k H L := by
      intro i hi
      exact Classical.byContradiction fun e => no ⟨i,List.mem_range.mp hi,e⟩
    have lim := List.nodup_range.length_le_of_subset sub
    rw [List.length_range,size] at lim
    omega
  obtain ⟨t,ht,miss⟩ := pick
  refine ⟨t,ht,?_⟩
  intro n res small large i hi
  have positive : 0 < scale k i := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) (bounds hi).1
  have lo := Nat.mul_le_mul_right n (bounds hi).1
  have up := Nat.mul_le_mul_right n (Nat.le_of_lt (bounds hi).2)
  rw [Nat.mul_assoc] at up
  apply cov.full (by omega) (by omega)
  intro b start stop mem
  apply miss
  apply List.mem_flatMap.mpr
  refine ⟨b,mem,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,?_⟩⟩
  refine List.mem_map.mpr ⟨b-scale k i*n,List.mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_sub_self start,Nat.mul_div_cancel_left _ positive,res]

private theorem disjoint (lt : a < b) (room : a*H+12 ≤ x) :
    a*(x+H)+12 ≤ b*x := by
  have e := Nat.mul_le_mul_right x (show a+1 ≤ b by omega)
  rw [Nat.succ_mul] at e
  rw [Nat.mul_add]
  omega

/-- A single horizontal change of phase at the base would require
a different defect at each scale in the same bounded interval. -/
theorem unchanged (g : Star u v) (cov : Survey u v M T L)
    (few : L.length < k) (small : M ≤ 3^k*x) (large : 6*(3^k*(x+H))+12 ≤ T)
    (room : 6*(3^k*H)+12 ≤ x) (one : Clear u v k x) (two : Clear u v k (x+H)) :
    colour u v (3^k*x)%5 = colour u v (3^k*(x+H))%5 := by
  apply Classical.byContradiction
  intro diff
  apply Nat.not_le_of_lt few
  apply charge (P := fun i a => scale k i*x ≤ a ∧ a < scale k i*(x+H)+12)
  · intro i hi
    have neq := preserve g one two diff hi
    apply Classical.byContradiction
    intro no
    apply neq
    have lo := Nat.mul_le_mul_right x (bounds hi).1
    have hi := Nat.mul_le_mul_right (x+H) (Nat.le_of_lt (bounds hi).2)
    rw [Nat.mul_assoc] at hi
    apply constant g (Nat.mul_le_mul_left _ (by omega))
    intro y start stop
    apply cov.full (by omega) (by omega)
    exact fun z zp zq mem => no ⟨z,mem,by omega,by omega⟩
  intro i j ij hj a first second
  have fits (d) (hd : d < k) : scale k d*H+12 ≤ x := by
    have e := Nat.mul_le_mul_right H (Nat.le_of_lt (bounds hd).2)
    rw [Nat.mul_assoc] at e
    omega
  rcases Nat.lt_or_gt_of_ne (different ij hj) with lt|lt
  · have := disjoint lt (fits i (by omega))
    omega
  have := disjoint lt (fits j hj)
  omega

end IMark.Long.Cascade.Band
