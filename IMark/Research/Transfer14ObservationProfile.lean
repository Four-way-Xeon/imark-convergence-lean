import IMark.Research.Transfer14ObservationLine

/-!
# Extending true histories to the left

The first bit in a history is the zero indicator immediately before
the centre. Two matching quotient words of length L determine the
division inputs at the last 2L+1 positions before the centre. Enumerate
the sixteen possible subtraction histories just before this window.
A previously known final segment can eliminate some of these choices.
-/

namespace IMark.Long.Rank.Observation.Left.History

open IMark.Long.Tracks

variable {x k n s i j v w L R T : Nat}

def Known (x L w : Nat) : Prop :=
  ∀ i, i < L → (Z (x-(i+1)) ↔ w.testBit i = true)

theorem Known.trim (h : Known x L w) (e : R ≤ L) : Known x R w :=
  fun _ hi => h _ (Nat.lt_of_lt_of_le hi e)

private def write (s : Nat) (b : Bool) := (s <<< 1) ||| b.toNat

private theorem first (s : Nat) (b : Bool) : (write s b).testBit 0 = b := by
  rw [write,Nat.testBit_or,Nat.testBit_shiftLeft]
  cases b <;> simp

private theorem rest (s : Nat) (b : Bool) (i : Nat) :
    (write s b).testBit (i+1) = s.testBit i := by
  have z : b.toNat.testBit (i+1) = false := by rw [Nat.testBit_succ]; cases b <;> simp
  simp [write,Nat.testBit_or,Nat.testBit_shiftLeft,z]

private theorem next (h : Known (x-1) k s) {b : Bool} (e : Z (x-1) ↔ b = true) :
    Known x (k+1) (write s b) := by
  intro i hi
  cases i with
  | zero => rwa [first]
  | succ i =>
    rw [rest,show x-(i+1+1) = x-1-(i+1) by omega]
    exact h _ (by omega)

private theorem seed (x k : Nat) : ∃ s < 2^k, Known x k s := by
  induction k generalizing x with
  | zero => exact ⟨0,by decide,fun _ h => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨s,hs,h⟩ := ih (x-1)
    by_cases e : Z (x-1)
    · refine ⟨write s true,?_,next h (iff_of_true e rfl)⟩
      rw [Nat.pow_succ]
      have : write s true = 2*s+1 := by
        apply Nat.eq_of_testBit_eq
        rintro (_|i)
        · rw [first]
          simp
        rw [rest,Nat.testBit_succ,show (2*s+1)/2 = s by omega]
      omega
    · refine ⟨write s false,?_,next h (iff_of_false e (by decide))⟩
      simp [write,Nat.shiftLeft_eq,Nat.pow_succ]
      omega

private def signal (v n : Nat) :=
  (decide (2 ∣ n) && v.testBit (n/2-1)) || (decide (3 ∣ n) && v.testBit (n/3-1))

private theorem signal_iff (d : 6 ∣ x) (p : n < x) (hn : 0 < n) (le : n ≤ 2*L+1)
    (a : Known (x/2) L v) (b : Known (x/3) L v) :
    signal v n = true ↔ 0 ∈ divValues 1 4 (x-n) := by
  simp only [signal,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  have half (e : 2 ∣ n) : v.testBit (n/2-1) = true ↔ Z ((x-n)/2) := by
    rw [← a _ (by omega),show x/2-(n/2-1+1) = (x-n)/2 by omega]
  have third (e : 3 ∣ n) : v.testBit (n/3-1) = true ↔ Z ((x-n)/3) := by
    rw [← b _ (by omega),show x/3-(n/3-1+1) = (x-n)/3 by omega]
  constructor
  · rintro (⟨e,z⟩|⟨e,z⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr
        ⟨2,by simp,by decide,by omega,by omega,rfl⟩,(half e).mp z⟩
    exact List.mem_map.mpr ⟨_,mem_divisions.mpr
      ⟨3,by simp,by decide,by omega,by omega,rfl⟩,(third e).mp z⟩
  intro g
  rcases gate_cases g with ⟨_,z⟩|⟨_,z⟩
  · exact Or.inl ⟨by omega,(half (by omega)).mpr z⟩
  exact Or.inr ⟨by omega,(third (by omega)).mpr z⟩

private def run (v : Nat) : Nat → Nat → Nat
  | 0,s => s
  | n+1,s => run v n (write s (!(s.testBit 3 || s.testBit 0 || signal v (n+1))))

private theorem replay (d : 6 ∣ x) (p : n+4 ≤ x) (le : n ≤ 2*L+1)
    (a : Known (x/2) L v) (b : Known (x/3) L v) (hk : 4 ≤ k)
    (h : Known (x-n) k s) : Known x (n+k) (run v n s) := by
  induction n generalizing k s with
  | zero => simpa [run] using h
  | succ n ih =>
    rw [run,show n+1+k = n+(k+1) by omega]
    apply ih (by omega) (by omega) (by omega)
    rw [show x-(n+1) = x-n-1 by omega] at h
    apply next h
    rw [show x-n-1 = x-(n+1) by omega]
    rw [show x-n-1 = x-(n+1) by omega] at h
    have l := h 3 (by omega)
    have r := h 0 (by omega)
    have g := signal_iff d (by omega) (by omega) le a b
    rw [show Z (x-(n+1)) ↔ _ from real_zero_iff (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ x-(n+1))]
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff]
    simp only [Z] at l r
    grind

private theorem agree (a : Known x L v) (b : Known x L w) : v % 2^L = w % 2^L := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]
  by_cases h : i < L
  · simp [h,← Bool.eq_iff_iff.mpr ((a i h).symm.trans (b i h))]
  simp [h]

private theorem transport (a : Known x L v) (eq : v % 2^L = w % 2^L) : Known x L w := by
  intro i hi
  rw [a i hi]
  have e := congrArg (fun t : Nat => t.testBit i) eq
  simp only [Nat.testBit_mod_two_pow,hi,decide_true,Bool.true_and] at e
  rw [e]

/-- Given incoming word v of length L and knowing the last R bits of
the desired word w, the test certifies its last T bits. -/
def Check (L v R T w : Nat) : Prop :=
  ∀ s : Fin 16, let z := run v (2*L+1) s.val
    z % 2^R = w % 2^R → z % 2^T = w % 2^T

instance : Decidable (Check L v R T w) := by unfold Check; infer_instance

theorem Check.apply (h : Check L v R T w) (d : 6 ∣ x) (p : 2*L+5 ≤ x)
    (lo : R ≤ 2*L+1) (hi : T ≤ 2*L+1)
    (a : Known (x/2) L v) (b : Known (x/3) L v) (e : Known x R w) : Known x T w := by
  obtain ⟨s,hs,q⟩ := seed (x-(2*L+1)) 4
  have t := replay d (by omega) (Nat.le_refl _) a b (Nat.le_refl 4) q
  exact transport (t.trim (by omega)) (h ⟨s,hs⟩ (agree (t.trim (by omega)) e))

/-- The least significant bit represents the position immediately
before the centre. The two words use 350 and 259 bits respectively.
The shorter cycle needs only the first 182 bits of the second word. -/
def evenWord : Nat :=
  0x8525294a5290a528525294a1494a5094a4a50948529494a14a5094290a52529429494290a5294a4a5094290

def oddWord : Nat :=
  0x214a525085294a5294a525085294a5214a52508525094214a5290a5294a5214a5

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

theorem extend6   : Check   3 oddWord  1   6 evenWord := by decide +kernel
theorem extend10  : Check   6 evenWord 3  10 oddWord  := by decide +kernel
theorem extend9   : Check  10 oddWord  0   9 evenWord := by decide +kernel
theorem extend19  : Check   9 evenWord 1  19 oddWord  := by decide +kernel
theorem extend36  : Check  19 oddWord  0  36 evenWord := by decide +kernel
theorem extend67  : Check  36 evenWord 1  67 oddWord  := by decide +kernel
theorem extend129 : Check  67 oddWord  0 129 evenWord := by decide +kernel
theorem extend259 : Check 129 evenWord 1 259 oddWord  := by decide +kernel

theorem toEven : Check 182 oddWord 0 350 evenWord := by decide +kernel
theorem toOdd  : Check 350 evenWord 0 182 oddWord := by decide +kernel

end IMark.Long.Rank.Observation.Left.History
