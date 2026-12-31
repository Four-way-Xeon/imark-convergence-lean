import IMark.Research.Density

/-!
# Sparse shells for a nonnegative integer weight

A linear bound along a subsequence of ternary exponents yields
arbitrarily late sparse multiplicative shells. A shell of width D
ternary digits costs at most C·D. This bound holds for every width
with the same coefficient C. Starts can be powers of three.
-/

namespace IMark.GrowthDisk

open Long.Density

variable {C D M a b : Nat}

private theorem longer (f : Nat → Nat) (n : Nat) (h : a ≤ b) :
    total f n a ≤ total f n b := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [total_add]
  exact Nat.le_add_right _ _

/-- An arbitrary factor M bounded by 3^D, with an explicit bound C*D.
No monotonicity or boundedness of the weights themselves is required. -/
theorem shell_bound (f : Nat → Nat)
    (h : ∀ R : Nat, ∃ j : Nat, R ≤ j ∧ total f 0 (3^j) ≤ C*(j+1))
    (hd : 0 < D) (hm : M ≤ 3^D) (R : Nat) :
    ∃ k : Nat, R ≤ 3^k ∧ total f (3^k) (M*3^k-3^k) ≤ C*D := by
  let K := C*D
  let A := fun j => 3^((R+j)*D)
  have high (j : Nat) : R ≤ A j := by
    have h₁ := Nat.le_mul_of_pos_right (R+j) hd
    exact Nat.le_trans (by omega : R ≤ (R+j)*D)
      (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  apply Classical.byContradiction
  intro no
  have large (j : Nat) : K+1 ≤ total f (A j) (M*A j-A j) :=
    Nat.lt_of_not_ge fun e => no ⟨_,high j,e⟩
  have grow (j : Nat) : (K+1)*j ≤ total f 0 (A j) := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have eq : A (j+1) = A j*3^D := by
        unfold A
        rw [← Nat.add_assoc,Nat.succ_mul,Nat.pow_add]
      have upper : M*A j ≤ A (j+1) := by
        rw [eq,Nat.mul_comm M]
        exact Nat.mul_le_mul_left _ hm
      have lower : A j ≤ A (j+1) := by
        rw [eq]
        exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      have more := longer f (A j) (Nat.sub_le_sub_right upper (A j))
      rw [Nat.mul_succ]
      apply Nat.le_trans (Nat.add_le_add ih (Nat.le_trans (large j) more))
      have sum := total_add f 0 (A j) (A (j+1)-A j)
      rw [Nat.add_sub_of_le lower,Nat.zero_add] at sum
      exact Nat.le_of_eq sum.symm
  obtain ⟨n,lo,hi⟩ := h ((R+(K*(R+1)+1))*D)
  let q := n/D
  have eq : R+(K*(R+1)+1) ≤ q := (Nat.le_div_iff_mul_le hd).mpr lo
  let j := q-R
  have qeq : R+j = q := Nat.add_sub_of_le (by omega)
  have bottom : A j ≤ 3^n := by
    unfold A
    rw [qeq]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)
  have top : n+1 ≤ (q+1)*D := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have bound : (K+1)*j ≤ K*(q+1) := by
    calc
      _ ≤ total f 0 (A j) := grow j
      _ ≤ total f 0 (3^n) := longer f 0 bottom
      _ ≤ C*(n+1) := hi
      _ ≤ C*((q+1)*D) := Nat.mul_le_mul_left _ top
      _ = K*(q+1) := by unfold K; ac_rfl
  rw [Nat.succ_mul,← qeq,Nat.add_right_comm R j 1,Nat.mul_add] at bound
  omega

/-- The coefficient is independent of both the chosen span q and
the lower cutoff R. One may take K = 2*B*C. -/
theorem shells (f : Nat → Nat)
    (h : ∃ C : Nat, ∀ R : Nat, ∃ j : Nat, R ≤ j ∧ total f 0 (3^j) ≤ C*(j+1))
    (B : Nat) (hb : 3 ≤ B) :
    ∃ K : Nat, ∀ q : Nat, 1 ≤ q → ∀ R : Nat, ∃ n : Nat,
      R ≤ n ∧ 0 < n ∧ total f n (B^(2*q)*n-n) ≤ K*q := by
  obtain ⟨C,hc⟩ := h
  refine ⟨2*B*C,?_⟩
  intro q hq R
  have hd : 0 < B*(2*q) := Nat.mul_pos (by omega) (by omega)
  have hm : B^(2*q) ≤ 3^(B*(2*q)) := by
    rw [Nat.pow_mul 3 B]
    exact Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_pow_self (a := 3) (n := B) (by decide))) _
  obtain ⟨k,lo,hi⟩ := shell_bound f hc hd hm R
  exact ⟨3^k,lo,Nat.pow_pos (by decide),by rwa [show 2*B*C*q = C*(B*(2*q)) by ac_rfl]⟩

end IMark.GrowthDisk
