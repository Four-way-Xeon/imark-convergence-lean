import IMark.Research.Transfer14RightRise
import IMark.Research.Transfer14RightFortyOne
import IMark.Research.Transfer14RightTwenty

/-!
# Iterating strict count increases on the right sample

Write R(j) for a losing heap at 20j+1. Fix any positive power b of
three. Starting from R, replace a set by the indices where its count
in [n,bn) increases when n is incremented. Every positive iterate
is infinite exactly in the pointwise-convergent case. On the other
branch all iterates vanish beyond one common threshold.
-/

namespace IMark.GrowthScale

open Long.Density

variable {P : Nat → Prop} {b c B n : Nat}

/-- Split a multiplicative window at its intermediate scale. -/
theorem shell_mul (hb : 0 < b) (hc : 0 < c) (P : Nat → Prop) (n : Nat) :
    shell (b*c) P n = shell b P n + shell c P (b*n) := by
  have e : (b*c-1)*n = (b-1)*n+(c-1)*(b*n) := by
    rw [← Nat.mul_assoc (c-1),← Nat.add_mul,Nat.sub_mul c 1 b,Nat.one_mul,Nat.mul_comm c b]
    have := Nat.le_mul_of_pos_right b hc
    congr 1
    omega
  have a : n+(b-1)*n = b*n := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left n hb
    omega
  unfold shell
  rw [e,total_add,a]

theorem shell_zero (none : ∀ m, B ≤ m → ¬ P m) (hn : B ≤ n) (b : Nat) :
    shell b P n = 0 := by
  suffices ∀ k, total (flag P) n k = 0 from this _
  intro k
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [total,flag,ite_eq_right (none _ hn),ih (by omega),Nat.zero_add]

theorem Interior.later (full : Interior b P) (hb : 1 < b) (N : Nat) :
    ∃ n, N ≤ n ∧ P n := by
  obtain ⟨a,c,_,lt,h⟩ := full
  have room := Nat.lt_pow_self (n := 2) hb
  have far : a*b^2+2 < c*b^2 := by
    have e := Nat.mul_le_mul_right (b^2) lt
    rw [Nat.succ_mul] at e
    omega
  obtain ⟨k,hk,m,lo,_,hit⟩ := h 2 (a*b^2+1) _ (by omega) (by omega) far N
  have := Nat.lt_pow_self (n := k) hb
  have := Nat.le_mul_of_pos_left (b^k) (by omega : 0 < a*b^2+1)
  exact ⟨m,by omega,hit⟩

end IMark.GrowthScale

namespace IMark.Long.RightFortyOne

open Rank Density IMark.GrowthScale
open scoped Classical

variable {B b j n q : Nat}

def Sample (j : Nat) := value 2 3 (20*j+1) = 0

def layer (b : Nat) : Nat → Nat → Prop
  | 0 => Sample
  | k+1 => Rise b (layer b k)

/-- The zero at the right of 20j is exactly the even left event
on a classified tail. -/
theorem sample_iff (law : Rays.Law B) (hj : B ≤ j) : Sample j ↔ Rays.event j := by
  have h := law.right (4*j) (by omega)
  rw [show 5*(4*j) = 20*j by omega,show 5*(4*j/2) = 10*j by omega,
    and_iff_right (by omega : 2 ∣ 4*j)] at h
  exact h

theorem sample_triple (law : Rays.Law B) (hj : B ≤ j) :
    Sample (3*j) ↔ Sample j := by
  rw [sample_iff law (by omega),sample_iff law hj,law.even (3*j) (by omega),
    and_iff_right (by omega : 3 ∣ 3*j),show 3*j/3 = j by omega]

theorem sample_off (law : Rays.Law B) (hj : B ≤ j) (off : ¬ 3 ∣ j) : ¬ Sample j :=
  fun h => off ((law.even _ hj).mp ((sample_iff law hj).mp h)).1

private theorem constant_step (law : Rays.Law B) (hn : B ≤ n) :
    shell 3 Sample n = shell 3 Sample (n+1) := by
  have e : flag Sample (3*n) = flag Sample n := by simp [flag,sample_triple law hn]
  have one : flag Sample (3*n+1) = 0 := by
    simp [flag,sample_off law (by omega : B ≤ 3*n+1) (by omega)]
  have two : flag Sample (3*n+1+1) = 0 := by
    simp only [flag,ite_eq_right (sample_off law (by omega : B ≤ 3*n+1+1) (by omega))]
  have shift := shell_step (by decide : 1 < 3) Sample n
  simp only [total,e,one,two] at shift
  omega

private theorem constant_three (law : Rays.Law B) (hn : B ≤ n) :
    shell 3 Sample n = shell 3 Sample B := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc,← constant_step law (by omega : B ≤ B+r)]
    exact ih (by omega)

theorem constant_shell (law : Rays.Law B) (hn : B ≤ n) (q : Nat) :
    shell (3^q) Sample n = q * shell 3 Sample B := by
  induction q generalizing n with
  | zero => simp [shell,total]
  | succ q ih =>
    rw [Nat.pow_succ',shell_mul (by decide) (Nat.pow_pos (by decide)),constant_three law hn,
      ih (by omega : B ≤ 3*n),Nat.succ_mul,Nat.add_comm]

private theorem positive_shell (law : Rays.Law B) : 0 < shell 3 Sample B := by
  obtain ⟨j,lo,_,z⟩ := RightTwenty.interval B
  have eq := constant_shell law lo 1
  rw [Nat.one_mul,Nat.pow_one] at eq
  rw [← eq]
  have pos := law.pos
  have left : flag Sample j = 1 := by
    have hit : Sample j := z
    simp [flag,hit]
  unfold shell
  rw [show (3-1)*j = (2*j-1)+1 by omega,total,left]
  omega

/-- One threshold suffices for all powers of three and all positive
iteration depths. -/
theorem vanish (law : Rays.Law B) (q k : Nat) :
    ∀ n, B ≤ n → ¬ layer (3^q) (k+1) n := by
  induction k with
  | zero =>
    intro n hn
    change ¬ shell (3^q) Sample n < shell (3^q) Sample (n+1)
    rw [constant_shell law hn,constant_shell law (by omega : B ≤ n+1)]
    omega
  | succ k ih =>
    intro n hn
    rw [layer]
    unfold Rise
    rw [shell_zero ih hn,shell_zero ih (by omega : B ≤ n+1)]
    omega

theorem sample_interior (pw : Pointwise 2 3) : IMark.GrowthScale.Interior 3 Sample := by
  have all : IMark.GrowthScale.Interior 3 Hit := interior pw
  apply all.rational (N := 0) (D := 3) (E := 2) (by decide)
  intro x _ hit
  refine ⟨3,1,3*x+2,by decide,by decide,by decide,by decide,?_,by omega,by omega⟩
  unfold Sample
  rw [show 20*(3*x+2)+1 = 60*x+41 by omega]
  exact hit

private theorem base_gt (hq : 0 < q) : 1 < 3^q := by
  have := Nat.lt_pow_self (n := q) (by decide : 1 < 3)
  omega

theorem layer_interior (pw : Pointwise 2 3) (hq : 0 < q) (k : Nat) :
    IMark.GrowthScale.Interior (3^q) (layer (3^q) k) := by
  induction k with
  | zero => exact (sample_interior pw).power (by decide) hq
  | succ k ih => exact ih.rise (base_gt hq)

/-- Any single positive iterate gives a pointwise test. -/
theorem layer_iff (hq : 0 < q) (k : Nat) :
    Pointwise 2 3 ↔ ∀ N, ∃ n, N ≤ n ∧ layer (3^q) (k+1) n := by
  refine ⟨fun pw => (layer_interior pw hq (k+1)).later (base_gt hq),?_⟩
  intro late
  apply Classical.byContradiction
  intro fail
  obtain ⟨B,law⟩ := Phase23.failure_iff_rays.mp fail
  obtain ⟨n,hn,hit⟩ := late B
  exact vanish law q k n hn hit

theorem rise_iff_pointwise (hq : 0 < q) :
    Pointwise 2 3 ↔ ∀ N, ∃ n, N ≤ n ∧
      shell (3^q) Sample n < shell (3^q) Sample (n+1) := layer_iff hq 0

/-- Exact constancy on the negative branch, with one positive
integer giving the slopes of all powers of three at once. -/
theorem failure_iff_constant : (¬ Pointwise 2 3) ↔
    ∃ B c, 0 < c ∧ ∀ n, B ≤ n → ∀ q, shell (3^q) Sample n = q*c := by
  constructor
  · intro fail
    obtain ⟨B,law⟩ := Phase23.failure_iff_rays.mp fail
    exact ⟨B,_,positive_shell law,fun _ hn => constant_shell law hn⟩
  rintro ⟨B,c,_,all⟩ pw
  obtain ⟨n,hn,rise⟩ := (rise_iff_pointwise (by decide : 0 < 1)).mp pw B
  rw [all n hn,all (n+1) (by omega)] at rise
  omega

end IMark.Long.RightFortyOne
