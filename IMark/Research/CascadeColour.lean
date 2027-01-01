import IMark.Research.CascadePack

/-!
# Extracting a separated subfamily

The colour classes are filters of the original ordered index list.
Their concatenation covers all input indices, so one of the nine
classes contains at least k entries. The first k of that class suffice.
-/

namespace IMark.Long.Cascade

private theorem total_le (F : Nat → List Nat) (L : List Nat) (a : Nat)
    (cap : ∀ t, (F t).length ≤ a) : (L.flatMap F).length ≤ L.length*a := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := cap t
    omega

theorem packed_of_colours {P : Nat → Prop} {N k H : Nat}
    (f c : Nat → Nat)
    (good : ∀ i, i < 9*k → N ≤ f i ∧ f i < 3457*N ∧ P (f i))
    (col : ∀ i, i < 9*k → c i < 9)
    (sep : ∀ i j, i < j → j < 9*k → c i = c j → f i+H ≤ f j ∨ f j+H ≤ f i) :
    Packed P N k H := by
  let L := List.range (9*k)
  let F := fun t : Nat => L.filter fun i => decide (c i = t)
  have some : ∃ t, k ≤ (F t).length := by
    apply Classical.byContradiction
    intro none
    have pos : 0 < k := Nat.lt_of_not_ge fun z => none ⟨0,by omega⟩
    have cap (t : Nat) : (F t).length ≤ k-1 :=
      Nat.le_sub_one_of_lt (Nat.lt_of_not_ge fun ge => none ⟨t,ge⟩)
    have sub : L ⊆ (List.range 9).flatMap F := by
      intro i hi
      exact List.mem_flatMap.mpr ⟨c i,List.mem_range.mpr (col i (List.mem_range.mp hi)),
        List.mem_filter.mpr ⟨hi,decide_eq_true rfl⟩⟩
    have le := Nat.le_trans (List.nodup_range.length_le_of_subset sub)
      (total_le F (List.range 9) _ cap)
    simp only [List.length_range] at le
    omega
  obtain ⟨t,count⟩ := some
  let index := fun i : Nat => ((F t)[i]?).getD 0
  have read (i : Nat) (hi : i < k) : index i = (F t)[i]'(by omega) := by
    unfold index
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  have info (i : Nat) (hi : i < k) : index i < 9*k ∧ c (index i) = t := by
    have mem : index i ∈ F t := by rw [read i hi]; exact List.getElem_mem _
    obtain ⟨a,b⟩ := List.mem_filter.mp mem
    exact ⟨List.mem_range.mp a,of_decide_eq_true b⟩
  have ordered : (F t).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨fun i => f (index i),fun i hi => good _ (info i hi).1,?_⟩
  intro i j ij hj
  have lt : index i < index j := by
    rw [read i (by omega),read j hj]
    exact List.pairwise_iff_getElem.mp ordered i j (by omega) (by omega) ij
  exact sep _ _ lt (info j hj).1 ((info i (by omega)).2.trans (info j hj).2.symm)

end IMark.Long.Cascade
