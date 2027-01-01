import IMark.Research.GrowthBadDigit
import IMark.Research.ComplexityGapGraph

/-!
# A finite-state recognizer of the powers of six needs a power-of-six base

Delete a repeated part of a sufficiently long positive prefix. The
shortened number is a power of six too, and hence divides the original.
After scaling it back, the two numbers differ by less than this divisor.
This elementary argument avoids any appeal to a general base theorem.
-/

namespace IMark.Long.SixWaves.Digits

open GrowthBad

variable {p b x y d j : Nat} {P : Nat → Prop}

theorem product_unit (prime : p=2 ∨ p=3) (first : ¬ p ∣ x) (second : ¬ p ∣ y) :
    ¬ p ∣ x*y := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod]
  rcases prime with rfl|rfl
  · rw [show x%2=1 by omega,show y%2=1 by omega]
    decide
  rcases (show x%3=1 ∨ x%3=2 by omega) with e|e <;>
    rcases (show y%3=1 ∨ y%3=2 by omega) with h|h <;> rw [e,h] <;> decide

theorem power_unit (prime : p=2 ∨ p=3) (unit : ¬ p ∣ x) (i : Nat) : ¬ p ∣ x^i := by
  induction i with
  | zero => rw [Nat.pow_zero]; rcases prime with rfl|rfl <;> decide
  | succ i ih => rw [Nat.pow_succ]; exact product_unit prime ih unit

private theorem base_of_power (hb : 0 < b) (hd : 0 < d) (eq : b^d=6^j) :
    ∃ k, b=6^k := by
  induction b using Nat.strongRecOn generalizing j with
  | ind b ih =>
    by_cases little : b=1
    · exact ⟨0,little⟩
    have big := Nat.one_lt_pow (Nat.ne_of_gt hd) (show 1 < b by omega)
    have pos : 0 < j := by
      by_cases e : j=0
      · rw [e,Nat.pow_zero] at eq;omega
      omega
    have six : 6 ∣ b^d := by
      rw [eq]
      cases j with
      | zero => omega
      | succ j => rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _
    have two : 2 ∣ b := Classical.byContradiction fun h =>
      power_unit (.inl rfl) h d (Nat.dvd_trans (by decide : 2 ∣ 6) six)
    have three : 3 ∣ b := Classical.byContradiction fun h =>
      power_unit (.inr rfl) h d (Nat.dvd_trans (by decide : 3 ∣ 6) six)
    obtain ⟨a,prod⟩ := (show 6 ∣ b by omega)
    rw [prod,Nat.mul_pow] at eq
    have le : d ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < 6)).mp
      (by rw [← eq]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    have sub : a^d=6^(j-d) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := d) (by decide : 0 < 6))
      rw [eq,← Nat.pow_add,Nat.add_sub_of_le le]
    obtain ⟨k,hk⟩ := ih a (by omega) (by omega) sub
    exact ⟨k+1,by rw [Nat.pow_succ',← hk,← prod]⟩

theorem append {N : Nat} {tag : Nat → Fin N} (hb : 1 < b)
    (step : ∀ {x y}, tag x=tag y → ∀ i, i < b → tag (b*x+i)=tag (b*y+i))
    (same : tag x=tag y) (k i : Nat) (small : i < b^k) :
    tag (b^k*x+i)=tag (b^k*y+i) := by
  induction k generalizing i with
  | zero => simp [show i=0 by simpa using small,same]
  | succ k ih =>
    have cap : i/b < b^k := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rwa [Nat.pow_succ] at small
    have eq (m : Nat) : b^(k+1)*m+i = b*(b^k*m+i/b)+i%b := by
      rw [Nat.pow_succ',Nat.mul_add,Nat.mul_assoc,Nat.add_assoc,Nat.div_add_mod]
    rw [eq x,eq y]
    exact step (ih _ cap) _ (Nat.mod_lt _ (by omega))

theorem group_digits (hb : 1 < b) (auto : Readable b P) (k : Nat) :
    Readable (b^k) P := by
  obtain ⟨N,tag,read,step⟩ := auto
  refine ⟨N,tag,read,?_⟩
  intro x y same i lt
  exact append (tag:=tag) hb step same k i lt

def SixPower (n : Nat) := ∃ k, n=6^k

private theorem close {a z r s : Nat} (first : z ∣ a+r) (second : z ∣ a+s)
    (hr : r < z) (hs : s < z) : a+r=a+s := by
  rcases Nat.lt_trichotomy (a+r) (a+s) with lo|eq|hi
  · have := Nat.le_of_dvd (by omega : 0 < a+s-(a+r)) (Nat.dvd_sub second first)
    omega
  · exact eq
  have := Nat.le_of_dvd (by omega : 0 < a+r-(a+s)) (Nat.dvd_sub first second)
  omega

theorem base (hb : 1 < b) (auto : Readable b SixPower) : ∃ k, b=6^k := by
  obtain ⟨N,tag,read,step⟩ := auto
  let k := b^(N+1+N)
  let n := 6^k
  have size : b^(N+1+N) < n := Nat.lt_pow_self (by decide)
  obtain ⟨i,j,lt,hi,same⟩ := Gaps.collision (fun i => tag (n/b^i))
  have pi : 0 < b^i := Nat.pow_pos (by omega)
  have pj : 0 < b^j := Nat.pow_pos (by omega)
  have t := Nat.mod_lt n pi
  have r := Nat.mod_lt n pj
  have high : b^(N+1) ≤ n/b^j := by
    rw [Nat.le_div_iff_mul_le pj,← Nat.pow_add]
    exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.le_of_lt size)
  have suffix := append hb step same i _ t
  rw [Nat.div_add_mod] at suffix
  let z := b^i*(n/b^j)+n%b^i
  obtain ⟨l,eq⟩ := (read suffix).mp (show SixPower n from ⟨k,rfl⟩)
  change z=6^l at eq
  have shorter : z ≤ n := by
    have quo := Nat.mul_le_mul_right (n/b^j)
      (Nat.pow_le_pow_right (show 0 < b by omega) (Nat.le_of_lt lt))
    have low : n/b^j ≤ n/b^i := (Nat.le_div_iff_mul_le pi).mpr (by
      rw [Nat.mul_comm]
      exact Nat.le_trans quo (Nat.mul_div_le _ _))
    have e := Nat.mul_le_mul_left (b^i) low
    have := Nat.div_add_mod n (b^i)
    unfold z
    omega
  have le : l ≤ k := (Nat.pow_le_pow_iff_right (by decide : 1 < 6)).mp
    (by rw [← eq];exact shorter)
  have div : z ∣ n := by rw [eq]; exact Nat.pow_dvd_pow 6 le
  have large : b^j < z := by
    have a := Nat.pow_lt_pow_right hb (show j < N+1 by omega)
    have h := Nat.le_mul_of_pos_left (n/b^j) pi
    exact Nat.lt_of_lt_of_le a (Nat.le_trans high (Nat.le_trans h (Nat.le_add_right _ _)))
  let d := j-i
  have flip : b^d*b^i = b^j := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega : i ≤ j)]
  have product : b^d*z = b^j*(n/b^j)+b^d*(n%b^i) := by
    unfold z
    rw [Nat.mul_add,← Nat.mul_assoc,flip]
  have err := Nat.mul_lt_mul_of_pos_left t (Nat.pow_pos (n := d) (by omega : 0 < b))
  rw [flip] at err
  have original : b^d*z=n := by
    rw [product]
    exact (close (by rw [← product]; exact Nat.dvd_mul_left _ _ : z ∣ _)
      (by rw [Nat.div_add_mod];exact div : z ∣ b^j*(n/b^j)+n%b^j)
      (by omega) (by omega)).trans (Nat.div_add_mod n _)
  apply base_of_power (by omega : 0 < b) (show 0 < d by unfold d;omega) (j := k-l)
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < z)
  rw [original,eq,← Nat.pow_add,Nat.sub_add_cancel le]

end IMark.Long.SixWaves.Digits
