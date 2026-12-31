import IMark.Research.GrowthShell
import IMark.Research.PhaseDensity

/-!
# Two simultaneous local budgets from one prefix bound

First choose the small budget K depending only on the short
multiplicative span B. The test may then choose an arbitrarily distant
factor A and a large span D. The second budget F may depend on all of
these. This order of quantifiers is needed for local rigidity.
-/

namespace IMark.GrowthDisk

open Long.Density Long.PhaseDensity

variable {f : Nat → Nat} {a n i j b k m u v : Nat}

/-- Logarithmic total weight on an unbounded subsequence of prefixes. -/
def Cheap (f : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ R : Nat, ∃ j : Nat, R ≤ j ∧ total f 0 (3^j) ≤ C*(j+1)

theorem within (f : Nat → Nat) (lo : a ≤ i) (hi : i+j ≤ a+k) :
    total f i j ≤ total f a k := by
  rw [show k = i-a+(j+(k-(i-a)-j)) by omega, total_add, Nat.add_sub_of_le lo,
    total_add f i j]
  omega

private theorem slice {Z : Nat → Nat} (inc : ∀ i, Z i ≤ Z (i+1))
    (hq : 0 < m) (small : total f (Z 0) (Z m-Z 0) ≤ k*m) :
    ∃ i, i < m ∧ total f (Z i) (Z (i+1)-Z i) ≤ k := by
  apply Classical.byContradiction
  intro bad
  have big (i : Nat) (hi : i ≤ m) :
      Z 0 ≤ Z i ∧ (k+1)*i ≤ total f (Z 0) (Z i-Z 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h₁,h₂⟩ := ih (by omega)
      have := inc i
      have g : k < total f (Z i) (Z (i+1)-Z i) :=
        Nat.lt_of_not_ge fun e => bad ⟨i,hi,e⟩
      rw [show Z (i+1)-Z 0 = Z i-Z 0+(Z (i+1)-Z i) by omega,
        total_add, Nat.add_sub_of_le h₁, Nat.mul_succ]
      omega
  have tail := (big m (Nat.le_refl _)).2
  rw [Nat.succ_mul] at tail
  omega

theorem budgets (h : Cheap f) (B : Nat) (hb : 3 ≤ B) :
    ∃ K, ∀ A D : Nat, 0 < A → 0 < D → ∃ F, ∀ R : Nat, ∃ x : Nat,
      R ≤ x ∧ 0 < x ∧ total f (A*x) (B*(A*x)-A*x) ≤ K ∧
        total f x (D*x-x) ≤ F := by
  obtain ⟨K,pick⟩ := shells f h B hb
  refine ⟨K,?_⟩
  intro A D ha hd
  let q := A+D
  have hq : 0 < q := by unfold q; omega
  have pow : q < B^q := Nat.lt_pow_self (by omega)
  have aBound : A ≤ B^q := by unfold q at *; omega
  have dBound : D ≤ B^q := by unfold q at *; omega
  refine ⟨K*q,?_⟩
  intro R
  obtain ⟨n,rn,hn,sn⟩ := pick q hq R
  let Z (i : Nat) := A*(B^i*n)
  have step (i : Nat) : Z (i+1) = B*Z i := by unfold Z; rw [Nat.pow_succ]; ac_rfl
  have mono (i : Nat) : Z i ≤ Z (i+1) := by
    rw [step]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have low : n ≤ Z 0 := by simpa [Z] using Nat.le_mul_of_pos_left n ha
  have high (i e : Nat) (hi : i ≤ q) (he : e ≤ B^q) :
      e*(B^i*n) ≤ B^(2*q)*n := by
    rw [Nat.two_mul,Nat.pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul he (Nat.pow_le_pow_right (by omega) hi))
  have cap : Z q ≤ B^(2*q)*n := high q A (Nat.le_refl _) aBound
  have wide : n ≤ B^(2*q)*n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have zle : Z 0 ≤ Z q := by
    unfold Z
    exact Nat.mul_le_mul_left A (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.zero_le q)))
  have short := Nat.le_trans (within f (i := Z 0) (j := Z q-Z 0)
    low (k := B^(2*q)*n-n) (by omega)) sn
  obtain ⟨i,hi,s⟩ := slice mono hq short
  rw [step] at s
  have start : n ≤ B^i*n := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have endpt := high i D (by omega) dBound
  have db := Nat.le_mul_of_pos_left (B^i*n) hd
  refine ⟨B^i*n,by omega,by omega,s,?_⟩
  exact Nat.le_trans (within f start (by omega)) sn

/-- A small weighted prefix forces a sparse interval of mismatches
arbitrarily far out, separately for every fixed factor M. -/
theorem sparse_mismatch (g : Row u v) (h : Cheap (deficit u v)) (M : Nat) :
    ∃ K : Nat, ∀ R : Nat, ∃ n, R ≤ n ∧ 0 < n ∧
      total (mismatch u v) n (M*n-n) ≤ K := by
  obtain ⟨C,pick⟩ := budgets h (3*M+3) (by omega)
  obtain ⟨A,D,ha,hd,test⟩ := local_rigidity g C
  obtain ⟨F,get⟩ := pick A (D*(M+1)+9) ha (by omega)
  refine ⟨D*(9*F),?_⟩
  intro R
  obtain ⟨n,hn,pos,first,second⟩ := get R
  refine ⟨n,hn,pos,test _ _ _ pos ?_ ?_⟩
  · intro x lo hi
    have top : x < M*n := by omega
    have lower := Nat.mul_le_mul_left A lo
    have up : 3*(A*x) ≤ (3*M+3)*(A*n) := by
      have q := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left A (Nat.le_of_lt top))
      rw [Nat.add_mul,show 3*M*(A*n) = 3*(A*(M*n)) by ac_rfl]
      omega
    exact Nat.le_trans (within _ lower (by omega)) first
  · intro d j lo hi hj
    have bot := Nat.le_mul_of_pos_left n lo
    have upper := Nat.mul_le_mul_right ((M+1)*n) hi
    have middle := Nat.mul_le_mul_left d (show n+(M*n-n) ≤ (M+1)*n by rw [Nat.succ_mul]; omega)
    rw [Nat.mul_add] at middle
    rw [Nat.add_mul, Nat.mul_assoc D] at second
    exact Nat.le_trans (within _ (by omega) (by omega)) second

end IMark.GrowthDisk
