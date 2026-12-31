import IMark.Research.TernaryAutomatic

/-!
# From a logarithmic subsequence to sparse multiplicative intervals

If some arbitrarily long prefixes have at most C hits per binary
digit, then for every factor M there are arbitrarily late intervals
[n,M*n) with at most C·D hits, where D is a positive integer such
that M ≤ 2^D. It suffices to test starts of the form 2^(j·D).

The argument is entirely finite. An extra hit in every successive
interval eventually outweighs the cost of the discarded prefix.
-/

namespace IMark.GrowthDisk

open Ternary

variable {P : Nat → Prop} {a b C D M : Nat}

/-- The list formulation used by the covering argument. -/
def Often (P : Nat → Prop) : Prop :=
  ∀ M : Nat, ∃ K : Nat, ∀ R : Nat, ∃ n : Nat, R ≤ n ∧
    ∃ L : List Nat, L.length ≤ K ∧ ∀ x, x ∈ L ↔ n ≤ x ∧ x < M*n ∧ P x

variable [DecidablePred P]

/-- The actual marked indices in [a,b), including the empty case b ≤ a. -/
def block (P : Nat → Prop) [DecidablePred P] (a b : Nat) :=
  ((List.range (b-a)).map (a+·)).filter fun x => decide (P x)

theorem mem_block (P : Nat → Prop) [DecidablePred P] (a b x : Nat) :
    x ∈ block P a b ↔ a ≤ x ∧ x < b ∧ P x := by
  simp only [block,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,e⟩,hx⟩
    exact ⟨by omega,by omega,hx⟩
  · rintro ⟨lo,hi,hx⟩
    exact ⟨⟨x-a,by omega,by omega⟩,hx⟩

theorem split (P : Nat → Prop) [DecidablePred P] (h : a ≤ b) :
    tally P a + (block P a b).length = tally P b := by
  have eq : List.range b = List.range a ++ (List.range (b-a)).map (a+·) := by
    rw [← List.range_add,Nat.add_sub_of_le h]
  unfold tally block
  rw [eq,List.filter_append,List.length_append]

theorem mono (P : Nat → Prop) [DecidablePred P] (h : a ≤ b) :
    tally P a ≤ tally P b := by
  rw [← split P h]
  exact Nat.le_add_right _ _

/-- Quantitative pigeonhole lemma. D can be any positive digit
width whose associated ratio covers the requested interval. -/
theorem often_bound (h : ∀ R : Nat, ∃ N : Nat, R ≤ N ∧ tally P N ≤ C*(N.log2+1))
    (hd : 0 < D) (hm : M ≤ 2^D) (R : Nat) :
    ∃ n, R ≤ n ∧ (block P n (M*n)).length ≤ C*D := by
  let K := C*D
  let A := fun j => 2^((R+j)*D)
  have high (j : Nat) : R ≤ A j := by
    have h₁ := Nat.le_mul_of_pos_right (R+j) hd
    exact Nat.le_trans (by omega : R ≤ (R+j)*D)
      (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  apply Classical.byContradiction
  intro no
  have large (j : Nat) : K+1 ≤ (block P (A j) (M*A j)).length :=
    Nat.lt_of_not_ge fun e => no ⟨_,high j,e⟩
  have grow (j : Nat) : (K+1)*j ≤ tally P (A j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have end_le : M*A j ≤ A (j+1) := by
        unfold A
        rw [← Nat.add_assoc,Nat.succ_mul,Nat.pow_add,Nat.mul_comm M]
        exact Nat.mul_le_mul_left _ hm
      have start_le : A j ≤ M*A j := by
        have := large j
        by_cases e : A j ≤ M*A j
        · exact e
        simp [block,Nat.sub_eq_zero_of_le (Nat.le_of_not_ge e)] at this
      rw [Nat.mul_succ]
      exact Nat.le_trans (Nat.add_le_add ih (large j))
        (by rw [split P start_le]; exact mono P end_le)
  obtain ⟨N,lo,hi⟩ := h (2^((R+(K*(R+1)+1))*D))
  have pos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) lo
  have ge := (Nat.le_log2 (Nat.ne_of_gt pos)).mpr lo
  let q := N.log2/D
  have eq : R+(K*(R+1)+1) ≤ q := (Nat.le_div_iff_mul_le hd).mpr ge
  let j := q-R
  have qeq : R+j = q := Nat.add_sub_of_le (by omega)
  have bottom : A j ≤ N := by
    unfold A
    rw [qeq]
    exact (Nat.le_log2 (Nat.ne_of_gt pos)).mp (Nat.div_mul_le_self _ _)
  have top : N.log2+1 ≤ (q+1)*D :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have bound : (K+1)*j ≤ K*(q+1) := by
    calc
      _ ≤ tally P (A j) := grow j
      _ ≤ tally P N := mono P bottom
      _ ≤ C*(N.log2+1) := hi
      _ ≤ C*((q+1)*D) := Nat.mul_le_mul_left _ top
      _ = K*(q+1) := by unfold K; ac_rfl
  rw [Nat.succ_mul,← qeq,Nat.add_right_comm R j 1,Nat.mul_add] at bound
  omega

theorem often_of_log (h : ∃ C : Nat, ∀ R : Nat, ∃ N : Nat,
    R ≤ N ∧ tally P N ≤ C*(N.log2+1)) : Often P := by
  obtain ⟨C,hc⟩ := h
  intro M
  let D := (M-1).log2+1
  have hm : M ≤ 2^D := by
    have := Nat.lt_log2_self (n := M-1)
    unfold D
    omega
  refine ⟨C*D,?_⟩
  intro R
  obtain ⟨n,hn,size⟩ := often_bound hc (Nat.succ_pos _) hm R
  exact ⟨n,hn,block P n (M*n),size,mem_block P n (M*n)⟩

theorem often_of_ternary (h : ∃ C : Nat, ∀ R : Nat, ∃ j : Nat,
    R ≤ j ∧ tally P (3^j) ≤ C*j) : Often P := by
  obtain ⟨C,hc⟩ := h
  apply often_of_log
  refine ⟨C,?_⟩
  intro R
  obtain ⟨j,hj,high⟩ := hc R
  have hp := Nat.pow_pos (n := j) (by decide : 0 < 3)
  have lo : j ≤ (3^j).log2 :=
    (Nat.le_log2 (Nat.ne_of_gt hp)).mpr (Nat.pow_le_pow_left (by decide) _)
  exact ⟨3^j,Nat.le_trans hj (Nat.le_of_lt (Nat.lt_pow_self (by decide))),
    Nat.le_trans high (Nat.mul_le_mul_left _ (by omega))⟩

/-- Failure of the sparse interval condition implies superlogarithmic
growth along the entire tail, with any prescribed integer coefficient. -/
theorem superlog_of_not_often (h : ¬ Often P) (C : Nat) :
    ∃ R, ∀ N, R ≤ N → C*(N.log2+1) < tally P N := by
  apply Classical.byContradiction
  intro no
  apply h
  apply often_of_log
  refine ⟨C,?_⟩
  intro R
  apply Classical.byContradiction
  intro dense
  exact no ⟨R,fun N hn => Nat.lt_of_not_ge fun e => dense ⟨N,hn,e⟩⟩

end IMark.GrowthDisk
