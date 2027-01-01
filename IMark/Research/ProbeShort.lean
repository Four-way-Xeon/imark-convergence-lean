import IMark.Research.ProbeGreedy
import IMark.Research.ProbeSafe

/-!
# A smaller computable period for the one-bit tests

For a block alphabet of size q, let C^((k+2)^d) bound the target count.
It suffices to take n(k) = q (floor(log₂ C)+1) (k+2)^d slots and find
any k for which H n(k) ≤ 2^k. We scan upwards to the first such k.
The explicit quadratic search limit below avoids constructing the old
depth parameter during evaluation.

Each table still covers triples of plays and is fixed before choosing
the test delay. The new period estimate is strictly smaller at every
allowed width. This is a comparison of two sufficient period bounds.
-/

namespace IMark.Driven.ProbeCover.Short

variable {C d H q k : Nat}

/-- Drop the final extra bit from the original slot estimate. -/
def samples (C d q k : Nat) := q*((C.log2+1)*(k+2)^d)

/-- A polynomial bound in the bit lengths of the parameters and the
number of divisors. Only the search bound is quadratic in this quantity. -/
def limit (C d H q : Nat) := ((H*q*(C.log2+1)).log2+d+5)^2

private theorem square (h : Nat) (base : 5 ≤ h) : h^2+2 ≤ 2^h := by
  induction base with
  | refl => decide
  | @step h hh ih =>
    have e := Nat.mul_le_mul_left h hh
    rw [Nat.pow_two] at ih ⊢
    rw [Nat.pow_succ 2, Nat.succ_mul, Nat.mul_succ]
    omega

private theorem scale (A d : Nat) :
    let k := (A.log2+d+5)^2
    A*(k+2)^d ≤ 2^k := by
  let h := A.log2+d+5
  have hh : 5 ≤ h := by unfold h; omega
  have le : A.log2+1 + h*d ≤ h^2 := by
    rw [Nat.pow_two]
    have e := Nat.mul_le_mul_left h (show d+1 ≤ h by unfold h; omega)
    rw [Nat.mul_succ] at e
    exact Nat.le_trans (Nat.add_le_add_right (by unfold h; omega : A.log2+1 ≤ h) (h*d))
      (by rw [Nat.add_comm]; exact e)
  change A*(h^2+2)^d ≤ 2^(h^2)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) le)
  rw [Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self) (Nat.pow_le_pow_left (square h hh) _)

theorem fits_limit : H*samples C d q (limit C d H q) ≤ 2^(limit C d H q) := by
  rw [samples,← Nat.mul_assoc,← Nat.mul_assoc]
  exact scale _ _

theorem limit_le_depth : limit C d H q ≤ depth C d H q := by
  let A := H*q*(C.log2+1)
  have small : (A.log2+d+5)^2 ≤ 2^(A.log2+d+5) :=
    Nat.le_trans (Nat.le_add_right _ 2) (square _ (by omega))
  refine Nat.le_trans small (Nat.pow_le_pow_right (by decide : 0 < 2) ?_)
  have := Nat.log2_le_self A
  have : A ≤ H*q*(C.log2+2) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Scan upward from i until a depth passes. The bound is inclusive. -/
def scan (test : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if test i then i else scan test (i+1) n

private theorem scan_ok {test : Nat → Bool} {i n : Nat} (last : test (i+n) = true) :
    test (scan test i n) = true := by
  induction n generalizing i with
  | zero => exact last
  | succ n ih =>
    rw [scan]
    split
    · assumption
    apply ih
    rwa [show i+1+n=i+(n+1) by omega]

private theorem scan_le {test : Nat → Bool} {i j : Nat} (n : Nat)
    (lo : i ≤ j) (pass : test j = true) : scan test i n ≤ j := by
  induction n generalizing i with
  | zero => exact lo
  | succ n ih =>
    rw [scan]
    split
    · exact lo
    next fail =>
      have : i ≠ j := by rintro rfl; contradiction
      exact ih (by omega)

def depth (C d H q : Nat) :=
  scan (fun k => decide (H*samples C d q k ≤ 2^k)) 0 (limit C d H q)

theorem space : H*samples C d q (depth C d H q) ≤ 2^(depth C d H q) := by
  apply of_decide_eq_true
  apply scan_ok (test := fun k => decide (H*samples C d q k ≤ 2^k))
  rw [Nat.zero_add]
  exact decide_eq_true fits_limit

theorem minimal (h : H*samples C d q k ≤ 2^k) : depth C d H q ≤ k :=
  scan_le (test := fun t => decide (H*samples C d q t ≤ 2^t))
    _ (Nat.zero_le _) (decide_eq_true h)

theorem shorter (hq : 0 < q) :
    samples C d q (depth C d H q) < slots C d q (ProbeCover.depth C d H q) := by
  have le : depth C d H q ≤ ProbeCover.depth C d H q :=
    Nat.le_trans (minimal fits_limit) limit_le_depth
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_of_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) d))) hq

theorem count (hq : 0 < q) :
    C^((k+2)^d)*(q-1)^samples C d q k < q^samples C d q k := by
  apply fits hq
  rw [Nat.pow_mul]
  exact Nat.pow_lt_pow_left Nat.lt_log2_self (Nat.ne_of_gt (Nat.pow_pos (by omega)))

end IMark.Driven.ProbeCover.Short

namespace IMark.Driven.Rules

open ProbeCover ProbeDecoder

def shortDepth (R : Rules) (H : Nat) :=
  Short.depth (coefficient R) R.D.length H (R.testSize^H)

def shortSlots (R : Rules) (H : Nat) :=
  Short.samples (coefficient R) R.D.length (R.testSize^H) (R.shortDepth H)

def shortPeriod (R : Rules) (H : Nat) := H * R.shortSlots H

def shortTable (R : Rules) (H : Nat) :=
  R.greedyAt H (R.shortDepth H) (R.shortSlots H)

/-- The period bound is strictly smaller for every permitted width.
Neither bound is claimed to be the least period of the resulting table. -/
theorem shortPeriod_lt (R : Rules) {H : Nat} (hH : R.w ≤ H) :
    R.shortPeriod H < R.probePeriod H := by
  have hq := Nat.mul_pos R.pairSize_pos R.radix_pos
  exact Nat.mul_lt_mul_of_pos_left (Short.shorter (Nat.pow_pos hq)) (Nat.lt_of_lt_of_le R.positive hH)

theorem shortTable_ok (R : Rules) {H : Nat} (hH : R.w ≤ H) :
    R.Plan H (R.shortPeriod H) (R.shortTable H) := by
  have hq : 0 < R.testSize^H := Nat.pow_pos (Nat.mul_pos R.pairSize_pos R.radix_pos)
  have pos : 0 < R.shortSlots H :=
    Nat.mul_pos hq (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
  exact R.greedyAt_ok hH pos Short.space (Short.count hq)

theorem uniform_iff_short (R : Rules) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.BitTest (R.shortTable R.w) T :=
  (R.shortTable_ok (Nat.le_refl _)).iff_bitTest

theorem uniform_iff_short_mixed (R : Rules) :
    (∃ c, R.PaperBound c) ↔
      ∃ T, ∀ a, ∃ truth, ProbeWindows.Bit R (R.shortTable R.w) truth a T :=
  ProbeWindows.uniform_iff_mixed (R.shortTable_ok (Nat.le_refl _))

theorem pointwise_iff_short (R : Rules) (truth : Bool) :
    ProbeWindows.Pointwise R ↔
      ∀ a, ∃ t, ∀ T, t ≤ T → ProbeWindows.Bit R (R.shortTable R.w) truth a T :=
  ProbeWindows.pointwise_iff_eventual (R.shortTable_ok (Nat.le_refl _)) truth

end IMark.Driven.Rules

namespace IMark.Driven.Rules.ShortExamples

def game14 : Rules := ⟨[1,4],[2,3],4,by decide,by decide,by simp,by simp⟩
def game23 : Rules := ⟨[2,3],[2,3],3,by decide,by decide,by simp,by simp⟩

/-- Parameters only. Neither of the very large tables is expanded. -/
theorem first_parameters :
    game14.shortDepth 4 = 106 ∧ game14.shortPeriod 4 = 44809654355049133300781250000000 := by
  decide +kernel

theorem second_parameters :
    game23.shortDepth 3 = 69 ∧ game23.shortPeriod 3 = 382194042205810546875 := by
  decide +kernel

end IMark.Driven.Rules.ShortExamples
