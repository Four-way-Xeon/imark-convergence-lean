import IMark.Research.RayLetterSplit

/-!
# A state/error inequality for sparse changes of two-prime parity

A dirty aligned block can be charged to one exceptional position.
Every clean block must instead have its own prefix state. Hence the
state lower bound loses at most one state per changed position.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthParity WeightBase Complexity

variable {A b c B N K k x y : Nat} {F : Nat → Nat} {f : Bool → Nat}

private theorem same_index {l : List Nat} (a : x ∈ l) (d : y ∈ l)
    (same : l.idxOf x=l.idxOf y) : x=y := by
  have ax := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr a)
  have ay := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr d)
  simp only [same] at ax
  exact ax.symm.trans ay

private theorem packing (hb : 1 < b) (M : DigitMachine b N F) (hits : List Nat)
    (P : Nat → Nat) (pos : ∀ i, 0 < P i) (inc : ∀ i j, i < j → P i < P j)
    (apart : ∀ i j, i < j → j ≤ K → ∃ r, r < b^k ∧
      (b^k*P i+r ∉ hits → b^k*P j+r ∉ hits → F (b^k*P i+r) ≠ F (b^k*P j+r))) :
    K < N+hits.length := by
  classical
  let Dirty (i : Nat) := ∃ m ∈ hits, b^k*P i ≤ m ∧ m < b^k*P i+b^k
  let tag (i : Nat) := if h : Dirty i then N+hits.idxOf (Classical.choose h)
    else (M.state (P i)).val
  have short (i : Nat) : tag i < N+hits.length := by
    unfold tag
    split
    · next h =>
        have atHit := List.idxOf_lt_length_iff.mpr (Classical.choose_spec h).1
        omega
    have := (M.state (P i)).isLt
    omega
  have distinct : ((List.range (K+1)).map tag).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj lt e
    unfold tag at e
    split at e <;> split at e
    · next left right =>
        obtain ⟨a,_,hi⟩ := Classical.choose_spec left
        obtain ⟨d,lo,_⟩ := Classical.choose_spec right
        have same := same_index a d (by omega)
        have l := Nat.mul_le_mul_left (b^k) (inc i j lt)
        rw [Nat.mul_succ] at l
        omega
    · have := (M.state (P j)).isLt;omega
    · have := (M.state (P i)).isLt;omega
    next left right =>
      obtain ⟨r,small,miss⟩ := apart i j lt (Nat.le_of_lt_succ (List.mem_range.mp hj))
      exact miss (fun h => left ⟨_,h,by omega,by omega⟩)
        (fun h => right ⟨_,h,by omega,by omega⟩)
        (M.aligned_blocks hb (pos i) (pos j) (Fin.ext e) small)
  have sub : (List.range (K+1)).map tag ⊆ List.range (N+hits.length) := by
    intro z mem
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (short i)
  have le := distinct.length_le_of_subset sub
  rw [List.length_map,List.length_range,List.length_range] at le
  exact le

private theorem budget (pa : 0 < A) (pk : 0 < K)
    (small : charge A*K < x) (i : Nat) (hi : i ≤ K) :
    x < 2*(A*(x/(2*A)+1+6*i)) ∧ A*(x/(2*A)+1+6*i)+1 ≤ x := by
  have lo := Nat.mul_div_le x (2*A)
  have lt := Nat.lt_mul_div_succ x (by omega : 0 < 2*A)
  rw [Nat.mul_succ] at lt
  rw [Nat.mul_assoc] at lo lt
  have large : 16*A ≤ charge A := by
    unfold charge
    rw [Nat.mul_pow,Nat.pow_two A]
    have := Nat.le_mul_of_pos_right A pa
    omega
  have need := Nat.mul_le_mul_right K large
  rw [Nat.mul_assoc 16] at need
  have cap := Nat.le_mul_of_pos_right A pk
  have le := Nat.mul_le_mul_left A hi
  rw [Nat.mul_add,Nat.mul_succ,Nat.mul_left_comm A 6]
  omega

/-- State complexity plus Hamming error on any fixed arithmetic column. -/
theorem tradeoff_late (hb : 1 < b) (a : Admits b c) (pa : 0 < A)
    (M : DigitMachine b N F) (hits : List Nat) (sep : f false ≠ f true) (k : Nat)
    (reads : ∀ m, 0 < m → (b^2*c)^k < 2*(A*m) → A*m < (b^2*c)^k → Probe m →
      A*m ∉ hits → F (A*m)=f (odd (A*m))) :
    (b*c)^k ≤ charge A*(N+hits.length) := by
  let K := N+hits.length
  let B := b^k
  let q := (b*c)^k/(2*A)+1
  let P (i : Nat) := A*(q+6*i)
  let L (i : Nat) := B*(q+6*i)
  have pk : 0 < K := by unfold K;have := (M.state 0).isLt;omega
  have pb : 0 < B := Nat.pow_pos (by omega)
  have qp : 0 < q := Nat.succ_pos _
  have pos (i : Nat) : 0 < P i := Nat.mul_pos pa (by omega)
  have inc (i j : Nat) (lt : i < j) : P i < P j :=
    Nat.mul_lt_mul_of_pos_left (by omega) pa
  have eq (i : Nat) : B*P i=A*L i := by unfold P L;ac_rfl
  apply Nat.le_of_not_gt
  intro small
  have room (i : Nat) (hi : i ≤ K) :
      (b^2*c)^k < 2*(B*P i) ∧ B*P i+B ≤ (b^2*c)^k := by
    have bound : (b*c)^k < 2*P i ∧ P i+1 ≤ (b*c)^k := budget pa pk small i hi
    have e : B*(b*c)^k=(b^2*c)^k := by unfold B;rw [← Nat.mul_pow,Nat.pow_two,Nat.mul_assoc]
    rw [← e,← Nat.mul_succ,← Nat.mul_left_comm B 2]
    exact ⟨Nat.mul_lt_mul_of_pos_left bound.1 pb,Nat.mul_le_mul_left _ bound.2⟩
  apply Nat.lt_irrefl K
  apply packing (k := k) hb M hits P pos inc
  intro i j lt top
  have narrow := Nat.mul_le_mul_left (charge A) (by omega : j-i ≤ K)
  obtain ⟨m,low,high,pure,pure',ne⟩ := pure_discrepancy hb a pa (by omega : 0 < j-i)
    (Nat.lt_of_le_of_lt narrow small) (L i)
  let r := A*m-A*L i
  have diff := Nat.mul_lt_mul_of_pos_left low pa
  have short : r < B := by unfold r B;omega
  have lhs : B*P i+r=A*m := by rw [eq];unfold r;omega
  have rhs : B*P j+r=A*(m+6*B*(j-i)) := by
    have more : L j=L i+6*B*(j-i) := by
      unfold L
      rw [Nat.mul_comm 6 B,Nat.mul_assoc B 6,← Nat.mul_add,
        show q+6*i+6*(j-i)=q+6*j by omega]
    rw [eq,more,Nat.mul_add,Nat.mul_add];unfold r;omega
  refine ⟨r,short,?_⟩
  change B*P i+r ∉ hits → B*P j+r ∉ hits → F (B*P i+r) ≠ F (B*P j+r)
  rw [lhs,rhs]
  intro clean left
  have lo := room i (by omega)
  have hi := room j top
  rw [reads m (by omega) (by omega) (by omega) pure clean,
    reads (m+6*B*(j-i)) (by omega) (by omega) (by omega) pure' left]
  change odd (A*m) ≠ odd (A*(m+6*B*(j-i))) at ne
  cases u : odd (A*m) <;> cases v : odd (A*(m+6*B*(j-i))) <;> rw [u,v] at ne
  · contradiction
  · exact sep
  · exact Ne.symm sep
  contradiction

/-- State complexity plus Hamming error on any fixed arithmetic column. -/
theorem tradeoff (hb : 1 < b) (a : Admits b c) (pa : 0 < A)
    (M : DigitMachine b N F) (hits : List Nat) (sep : f false ≠ f true) (k : Nat)
    (reads : ∀ m, 0 < m → A*m < (b^2*c)^k → A*m ∉ hits → F (A*m)=f (odd (A*m))) :
    (b*c)^k ≤ charge A*(N+hits.length) := by
  exact tradeoff_late hb a pa M hits sep k (fun m p _ cap _ => reads m p cap)

end IMark.Long.OffsetGrid.StateCost
