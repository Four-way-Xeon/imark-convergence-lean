import IMark.Research.ScaleTransfer
import IMark.Research.ComplexityAutomatic

/-!
# A regularly spaced grid inside every automatic set with interior

If the normalized positions of the marked integers have interior in base
b and a finite machine recognizes them, every sufficiently fine cell in
one cylinder contains a mark within a fixed additional number of digits,
after grouping digits into blocks of a common length. Finite prefix errors
and a residue restriction are allowed.
-/

namespace IMark.GrowthScale.AutomaticGrid

open Long.Complexity

variable {P : Nat → Prop} {b x y i j k d A N m r : Nat} {F : Nat → Nat}

def Hit (b : Nat) (P : Nat → Prop) (x k : Nat) :=
  ∃ n, x*b^k ≤ n ∧ n < (x+1)*b^k ∧ P n

def Grid (b : Nat) (P : Nat → Prop) (p h : Nat) :=
  ∀ k y, p*b^k ≤ y → y < (p+1)*b^k → Hit b P y h

/-- A finite family of yes/no tests has two simultaneous equal columns. -/
private theorem recurrence (T : Nat → Nat → Prop) (S : Nat) :
    ∃ i j, i < j ∧ ∀ q, q < S → (T q i ↔ T q j) := by
  suffices aux : ∀ s, ∃ U : Nat → Prop, (∀ a, ∃ n, a ≤ n ∧ U n) ∧
      ∀ i j, U i → U j → ∀ q, q < s → (T q i ↔ T q j) by
    obtain ⟨U,often,same⟩ := aux S
    obtain ⟨i,_,u⟩ := often 0
    obtain ⟨j,lt,v⟩ := often (i+1)
    exact ⟨i,j,lt,same i j u v⟩
  intro s
  induction s with
  | zero => exact ⟨fun _ => True,fun a => ⟨a,Nat.le_refl _,trivial⟩,by intros; omega⟩
  | succ s ih =>
    obtain ⟨U,often,same⟩ := ih
    by_cases many : ∀ a, ∃ n, a ≤ n ∧ U n ∧ T s n
    · refine ⟨fun n => U n ∧ T s n,many,?_⟩
      rintro i j ⟨hi,ti⟩ ⟨hj,tj⟩ q lt
      by_cases eq : q=s
      · subst q; exact iff_of_true ti tj
      exact same i j hi hj q (by omega)
    obtain ⟨a,no⟩ := Classical.not_forall.mp many
    refine ⟨fun n => U n ∧ ¬ T s n,?_,?_⟩
    · intro z
      obtain ⟨n,hn,good⟩ := often (a+z)
      exact ⟨n,by omega,good,fun tn => no ⟨n,by omega,good,tn⟩⟩
    rintro i j ⟨hi,ti⟩ ⟨hj,tj⟩ q lt
    by_cases eq : q=s
    · subst q; exact iff_of_false ti tj
    exact same i j hi hj q (by omega)

private theorem split_hit (hb : 1 < b) :
    Hit b P x (i+j) ↔ ∃ y, x*b^i ≤ y ∧ y < (x+1)*b^i ∧ Hit b P y j := by
  have pos : 0 < b^j := Nat.pow_pos (by omega)
  unfold Hit
  rw [Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
  constructor
  · rintro ⟨n,lo,hi,p⟩
    exact ⟨n/b^j,(Nat.le_div_iff_mul_le pos).mpr lo,(Nat.div_lt_iff_lt_mul pos).mpr hi,
      n,(Nat.le_div_iff_mul_le pos).mp (Nat.le_refl _),
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _),p⟩
  rintro ⟨y,lo,hi,n,l,h,p⟩
  exact ⟨n,Nat.le_trans (Nat.mul_le_mul_right _ lo) l,
    Nat.lt_of_lt_of_le h (Nat.mul_le_mul_right _ hi),p⟩

private theorem pad (hb : 1 < b) (same : ∀ x, A ≤ x → (Hit b P x i ↔ Hit b P x j))
    (hx : A ≤ x) : Hit b P x (k+i) ↔ Hit b P x (k+j) := by
  rw [split_hit hb,split_hit hb]
  have low := Nat.le_mul_of_pos_right x (Nat.pow_pos (n := k) (by omega : 0 < b))
  constructor
  · rintro ⟨y,lo,hi,hit⟩
    exact ⟨y,lo,hi,(same y (by omega)).mp hit⟩
  rintro ⟨y,lo,hi,hit⟩
  exact ⟨y,lo,hi,(same y (by omega)).mpr hit⟩

private def key (M : DigitMachine b N F) (m x : Nat) :=
  x%m + m*(M.state x).val

private theorem copy (M : DigitMachine b N F) (hb : 1 < b) (hm : 0 < m)
    (ha : 0 < A) (test : Nat → Nat → Prop)
    (read : ∀ n, A ≤ n → (P n ↔ test (n%m) (F n)))
    (hx : A ≤ x) (hy : A ≤ y) (eq : key M m x = key M m y) :
    Hit b P x k → Hit b P y k := by
  rintro ⟨n,lo,hi,hit⟩
  obtain ⟨res,st⟩ := pair_unique (Nat.mod_lt x hm) (Nat.mod_lt y hm) eq
  rw [Nat.succ_mul,Nat.mul_comm x] at hi
  rw [Nat.mul_comm x] at lo
  let t := n-b^k*x
  have short : t < b^k := by unfold t; omega
  have e : b^k*x+t=n := Nat.add_sub_of_le lo
  have large : A ≤ b^k*y+t := by
    have := Nat.le_mul_of_pos_left y (Nat.pow_pos (n := k) (by omega : 0 < b))
    omega
  refine ⟨b^k*y+t,by rw [Nat.mul_comm];omega,by rw [Nat.succ_mul,Nat.mul_comm y];omega,?_⟩
  have hn : A ≤ n := by
    have := Nat.le_mul_of_pos_left x (Nat.pow_pos (n := k) (by omega : 0 < b))
    omega
  rw [read n hn,← e,M.aligned_blocks hb (by omega) (by omega) (Fin.ext st) short,
    Nat.add_mod,Nat.mul_mod,res,← Nat.mul_mod,← Nat.add_mod] at hit
  exact (read _ large).mpr hit

/-- Beyond a fixed suffix length, the existence of a marked completion
depends periodically on the length. The period works for all prefixes. -/
theorem periodic (M : DigitMachine b N F) (hb : 1 < b) (hm : 0 < m)
    (ha : 0 < A) (test : Nat → Nat → Prop)
    (read : ∀ n, A ≤ n → (P n ↔ test (n%m) (F n))) :
    ∃ H d, 0 < d ∧ ∀ x, A ≤ x → ∀ k, H ≤ k → (Hit b P x k ↔ Hit b P x (k+d)) := by
  let T (q k : Nat) := ∃ x, A ≤ x ∧ key M m x = q ∧ Hit b P x k
  obtain ⟨i,j,lt,same⟩ := recurrence T (m*N)
  have agree (x : Nat) (hx : A ≤ x) : Hit b P x i ↔ Hit b P x j := by
    have bound : key M m x < m*N := pair_lt (Nat.mod_lt x hm) (M.state x).isLt
    constructor
    · intro h
      obtain ⟨y,hy,eq,hit⟩ := (same _ bound).mp ⟨x,hx,rfl,h⟩
      exact copy M hb hm ha test read hy hx eq hit
    intro h
    obtain ⟨y,hy,eq,hit⟩ := (same _ bound).mpr ⟨x,hx,rfl,h⟩
    exact copy M hb hm ha test read hy hx eq hit
  refine ⟨i,j-i,by omega,?_⟩
  intro x hx k hk
  have h := pad (k := k-i) hb agree hx
  rwa [show k-i+i=k by omega,show k-i+j=k+(j-i) by omega] at h

private theorem cylinder (hb : 1 < b) (full : Interior b P) (A : Nat) :
    ∃ p, 0 < p ∧ A ≤ p ∧ ∀ k y, p*b^k ≤ y → y < (p+1)*b^k →
      ∀ H, ∃ h, H ≤ h ∧ Hit b P y h := by
  obtain ⟨l,s,hl,ls,hit⟩ := full
  let p := l*b^A
  have pa := Nat.le_mul_of_pos_left (b^A) hl
  have lt : A < p := Nat.lt_of_lt_of_le (Nat.lt_pow_self hb) pa
  refine ⟨p,by omega,by omega,?_⟩
  intro k y lo hi H
  have inside : (y+1)*b^3 ≤ s*b^(A+k+3) := by
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    have up := Nat.mul_le_mul_right (b^A) ls
    rw [Nat.succ_mul] at up
    have high : p+1 ≤ s*b^A := by unfold p; have := Nat.pow_pos (n := A) (by omega : 0 < b);omega
    exact Nat.mul_le_mul_right _ (Nat.le_trans hi (Nat.mul_le_mul_right _ high))
  have left : l*b^(A+k+3) < y*b^3+1 := by
    rw [Nat.pow_add,Nat.pow_add,← Nat.mul_assoc,← Nat.mul_assoc]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ lo)
  have wide := Nat.lt_pow_self (n := 3) hb
  rw [Nat.succ_mul] at inside
  obtain ⟨j,hj,n,low,high,mark⟩ := hit _ _ _ left (show y*b^3+1 < y*b^3+2 by omega)
    (by omega) H
  refine ⟨3+j,by omega,n,?_,?_,mark⟩
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) low
  rw [Nat.pow_add,← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt high (Nat.mul_lt_mul_of_pos_right
    (by rw [Nat.succ_mul]; omega) (Nat.pow_pos (by omega)))

theorem grid (hb : 1 < b) (hm : 0 < m) (ha : 0 < A) (test : Nat → Nat → Prop)
    (read : ∀ n, A ≤ n → (P n ↔ test (n%m) (F n)))
    (full : Interior b P) (aut : Automatic b F) :
    ∃ d p h, 0 < d ∧ 0 < p ∧ Grid (b^d) P p h := by
  obtain ⟨N,⟨M⟩⟩ := aut
  obtain ⟨H,d,hd,cycle⟩ := periodic M hb hm ha test read
  have big : 1 < b^d := Nat.one_lt_pow (by omega) hb
  obtain ⟨p,hp,pa,often⟩ := cylinder big (full.power hb hd) A
  refine ⟨d,p,H,hd,hp,?_⟩
  intro k y lo hi
  have ya : A ≤ y := Nat.le_trans pa (Nat.le_trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))) lo)
  obtain ⟨h,hh,here⟩ := often k y lo hi H
  have reduce (z : Nat) : Hit (b^d) P y (H+z) → Hit (b^d) P y H := by
    induction z with
    | zero => exact id
    | succ z ih =>
      intro h₁
      apply ih
      have enough := Nat.le_mul_of_pos_left (H+z) hd
      have step := cycle y ya (d*(H+z)) (by omega)
      unfold Hit at *
      rw [← Nat.pow_mul,show d*(H+(z+1))=d*(H+z)+d by rw [← Nat.add_assoc,Nat.mul_succ]] at h₁
      rw [← Nat.pow_mul]
      exact step.mpr h₁
  exact reduce (h-H) (by rwa [Nat.add_sub_of_le hh])

end IMark.GrowthScale.AutomaticGrid
