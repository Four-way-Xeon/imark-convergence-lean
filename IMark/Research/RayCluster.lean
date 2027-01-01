import IMark.Research.RayRates
import IMark.Research.Cascade

/-!
# Large samples in a four-percent interval

Every large multiplicative shell supplies a short subinterval. Sort the
witnesses and inspect the elements at indices 0,k,...,208k. Two
consecutive selected elements have ratio at most 26/25, as
(26/25)^208 > 3457.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Cascade Rank

variable {u v k N H : Nat} {P : Nat → Prop}

theorem sorted (h : Packed P N k H) :
    ∃ f : Nat → Nat, (∀ i, i < k → N ≤ f i ∧ f i < 3457*N ∧ P (f i)) ∧
    ∀ i j, i < j → j < k → f i+H ≤ f j := by
  obtain ⟨g,w,s⟩ := h
  let L := (List.range k).map g
  let R := fun a b : Nat => a+H ≤ b ∨ b+H ≤ a
  have sep : L.Pairwise R := by
    unfold L
    rw [List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact s _ _ ij hj
  let cmp := fun a b : Nat => decide (a ≤ b)
  let T := L.mergeSort cmp
  have pair : T.Pairwise R := (List.mergeSort_perm L cmp).symm.pairwise sep (fun h => h.symm)
  have ord : T.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := cmp) (by simp [cmp]; omega) (by simp [cmp]; omega) L
    simpa [T,cmp] using h
  have len : T.length = k := by simp [T,L]
  let f := fun i : Nat => (T[i]?).getD 0
  have read (i : Nat) (hi : i < k) : f i = T[i]'(by omega) := by
    unfold f
    rw [List.getElem?_eq_getElem (by omega)]
    rfl
  refine ⟨f,?_,?_⟩
  · intro i hi
    have mem : f i ∈ T := by rw [read i hi]; exact List.getElem_mem _
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp (List.mem_mergeSort.mp mem)
    rw [← eq]
    exact w j (List.mem_range.mp hj)
  intro i j ij hj
  rw [read i (by omega),read j hj]
  have a := List.pairwise_iff_getElem.mp ord i j (by omega) (by omega) ij
  have b := List.pairwise_iff_getElem.mp pair i j (by omega) (by omega) ij
  unfold R at b
  omega

private theorem block (f : Nat → Nat) (span : ∀ t : Nat, t ≤ 208 →
    N ≤ f t ∧ f t < 3457*N) : ∃ t : Nat, t < 208 ∧ 25*f (t+1) ≤ 26*f t := by
  apply Classical.byContradiction
  intro bad
  have growth (t : Nat) (ht : t ≤ 208) : 26^t*N ≤ 25^t*f t := by
    induction t with
    | zero => simpa using (span 0 (by decide)).1
    | succ t ih =>
      have e : 26*f t ≤ 25*f (t+1) := Nat.le_of_lt
        (Nat.lt_of_not_ge (fun le => bad ⟨t,by omega,le⟩))
      have a := Nat.mul_le_mul_left 26 (ih (by omega))
      have b := Nat.mul_le_mul_left (25^t) e
      rw [Nat.mul_left_comm (25^t) 26] at b
      rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc, Nat.mul_assoc,
        Nat.mul_left_comm (26^t) 26]
      exact Nat.le_trans a b
  have num : 25^208*3457 ≤ 26^208 := by decide +kernel
  have lo := Nat.mul_le_mul_right N num
  rw [Nat.mul_assoc] at lo
  have lt := Nat.mul_lt_mul_of_pos_left (span 208 (Nat.le_refl _)).2
    (Nat.pow_pos (n := 208) (by decide : 0 < 25))
  exact Nat.not_lt_of_ge (Nat.le_trans lo (growth 208 (Nat.le_refl _))) lt

theorem cluster
    (h : Packed (extra u v) N (208*k+1) 10000000000000) :
    ∃ a, N ≤ a ∧ a < 3457*N ∧ ∃ f : Nat → Nat,
    (∀ i, i < k → a ≤ f i ∧ 100*f i ≤ 104*a ∧ extra u v (f i)) ∧
    (∀ i j, i < j → j < k → f i+10000000000000 ≤ f j) := by
  obtain ⟨f,w,s⟩ := sorted h
  have ok (t : Nat) (ht : t ≤ 208) : t*k < 208*k+1 := by
    have := Nat.mul_le_mul_right k ht
    omega
  obtain ⟨t,ht,le⟩ := block (fun t => f (t*k)) (N := N) (fun t ht =>
    ⟨(w _ (ok t ht)).1,(w _ (ok t ht)).2.1⟩)
  have endpt := ok (t+1) ht
  change 25*f ((t+1)*k) ≤ 26*f (t*k) at le
  rw [Nat.succ_mul t k] at le endpt
  obtain ⟨lb,ub,_⟩ := w _ (ok t (by omega))
  refine ⟨f (t*k),lb,ub,fun i => f (t*k+i),?_,?_⟩
  · intro i hi'
    have right := s (t*k+i) (t*k+k) (by omega) endpt
    have left : f (t*k) ≤ f (t*k+i) := by
      by_cases z : i = 0
      · simp [z]
      have := s (t*k) (t*k+i) (by omega) (by omega)
      omega
    exact ⟨left,by dsimp;omega,(w _ (by omega)).2.2⟩
  exact fun i j ij hj => s _ _ (by omega) (by omega)

theorem pointwise_iff_samples (g : Star u v) :
    Pointwise u v ↔ ∀ k, Samples u v k := by
  refine ⟨?_,pointwise_of_samples g⟩
  intro p k
  let N := 50000000000000000 + 10000000000000 * 3^(shellCost u*(208*k+1))
  have h := packed g p (208*k+1) 10000000000000 N (by omega) (by decide) (by unfold N; omega)
  obtain ⟨a,ha,_,f,w,s⟩ := cluster h
  exact ⟨a,by unfold N at ha;omega,f,w,s⟩

end IMark.Long.OutcomeLoss.Direction
