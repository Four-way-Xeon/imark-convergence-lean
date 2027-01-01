import IMark.Scatter
import IMark.Certificate

/-!
# Two-sided Boolean information on residue classes

Each event has a mask of residues where it might hold and a mask
where it might fail. Both bits are allowed to be set. A subtraction
rotates a mask. Exact division by d spreads the mask by d, then
folds the resulting d copies of the residue interval. All masks are
natural numbers. Only the low w bits are observed.
-/

namespace IMark.Long.Planes

open IMark.Bits

variable {w x y s v d n : Nat}

def Read (w x n : Nat) := x.testBit (n%w) = true

def full (w : Nat) := 2^w - 1

theorem read_full (hw : 0 < w) (n : Nat) : Read w (full w) n := by
  unfold Read full
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact Nat.mod_lt _ hw

theorem read_or : Read w (x ||| y) n ↔ Read w x n ∨ Read w y n := by
  simp [Read]

theorem read_and : Read w (x &&& y) n ↔ Read w x n ∧ Read w y n := by
  simp [Read]

theorem read_flip (hw : 0 < w) : Read w (flipLow w x) n ↔ ¬ Read w x n :=
  flipLow_spec (Nat.mod_lt _ hw)

def rotate (w s x : Nat) : Nat :=
  (((x % 2^w) ||| (x <<< w)) >>> (w-s)) % 2^w

private theorem twice {j : Nat} (hj : j < 2*w) :
    ((x % 2^w) ||| (x <<< w)).testBit j = true ↔ x.testBit (j%w) = true := by
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_mod_two_pow,Bool.and_eq_true,
    decide_eq_true_eq,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h : j < w
  · rw [Nat.mod_eq_of_lt h]
    simp [h,Nat.not_le.mpr h]
  rw [Nat.mod_eq_sub_mod (by omega : j ≥ w),Nat.mod_eq_of_lt (by omega : j-w < w)]
  simp [h,show w ≤ j by omega]

theorem read_rotate (hw : 0 < w) (sv : v%w = s) (hn : v ≤ n) :
    Read w (rotate w s x) n ↔ Read w x (n-v) := by
  subst s
  have r := Nat.mod_lt n hw
  have t := Nat.mod_lt v hw
  have eq : (w-v%w+n%w)%w = (n-v)%w := by
    calc (w-v%w+n%w)%w
      _ = (w-v%w+((n-v)+v%w)%w)%w := by rw [Nat.add_mod_mod (n-v) v w,Nat.sub_add_cancel hn]
      _ = (w-v%w+((n-v)+v%w))%w := Nat.add_mod_mod _ _ _
      _ = (n-v)%w := by rw [show w-v%w+((n-v)+v%w)=n-v+w by omega,Nat.add_mod_right]
  unfold Read rotate
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_shiftRight,twice (by omega),eq]
  simp [r]

def multiples (w d : Nat) := striped d (w.log2+1) 1 (full w)

theorem read_multiples (hw : 0 < w) (hd : 2 ≤ d) (dw : d ∣ w) :
    Read w (multiples w d) n ↔ d ∣ n := by
  have lt := Nat.mod_lt n hw
  have qlt : n%w/d < w := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) lt
  have bound := Nat.lt_log2_self (n := w)
  have cap : w < d * 2^(w.log2+1) :=
    Nat.lt_of_lt_of_le bound (Nat.le_mul_of_pos_left _ (by omega))
  unfold Read multiples full
  rw [striped_eq_spread hd,spread_spec (by omega),Nat.dvd_mod_iff dw,
    Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  omega

def liftDiv (w d x : Nat) :=
  let y := striped d (w.log2+1) 1 x
  (y ||| (y >>> w) ||| (y >>> (2*w))) % 2^w

private theorem threeRanges {j : Nat} (hj : j < 3*w) :
    j = j%w ∨ j = w+j%w ∨ j = 2*w+j%w := by
  by_cases h : j < w
  · left; rw [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (by omega : w ≤ j)]
  by_cases h' : j-w < w
  · rw [Nat.mod_eq_of_lt h']; omega
  rw [Nat.mod_eq_sub_mod (by omega : w ≤ j-w),Nat.mod_eq_of_lt (by omega : j-w-w < w)]
  omega

theorem lift_read (hw : 0 < w) (hd : d = 2 ∨ d = 3)
    (dvd : d ∣ n) (child : Read w x (n/d)) : Read w (liftDiv w d x) n := by
  let j := d*(n/d%w)
  have r := Nat.mod_lt (n/d) hw
  have size : j < 3*w := by unfold j; rcases hd with rfl|rfl <;> omega
  have eq : j%w = n%w := by unfold j; rw [Nat.mul_mod_mod,Nat.mul_div_cancel' dvd]
  have h := threeRanges size
  rw [eq] at h
  have hit : (striped d (w.log2+1) 1 x).testBit j = true := by
    rw [striped_eq_spread (by omega),spread_spec (by omega)]
    have bound := Nat.lt_log2_self (n := w)
    refine ⟨Nat.mul_lt_mul_of_pos_left (Nat.lt_trans r bound) (by omega),Nat.dvd_mul_right _ _,?_⟩
    unfold j
    rw [Nat.mul_div_cancel_left _ (by omega)]
    exact child
  unfold Read liftDiv
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,
    Nat.testBit_shiftRight,Nat.testBit_shiftRight]
  refine ⟨Nat.mod_lt _ hw,?_⟩
  rcases h with e|e|e
  · exact .inl (.inl (by rwa [← e]))
  · exact .inl (.inr (by rwa [← e]))
  exact .inr (by rwa [← e])

structure Band where
  yes : Nat
  no : Nat

namespace Band

variable {P Q : Prop} {b c : Band}

def Holds (w : Nat) (b : Band) (n : Nat) (P : Prop) :=
  (P → Read w b.yes n) ∧ (¬P → Read w b.no n)

def neg (b : Band) : Band := ⟨b.no,b.yes⟩
def conj (b c : Band) : Band := ⟨b.yes &&& c.yes,b.no ||| c.no⟩
def disj (b c : Band) : Band := ⟨b.yes ||| c.yes,b.no &&& c.no⟩
def meet (b c : Band) : Band := ⟨b.yes &&& c.yes,b.no &&& c.no⟩
def back (w s : Nat) (b : Band) : Band := ⟨rotate w s b.yes,rotate w s b.no⟩
def divide (w d : Nat) (b : Band) : Band :=
  ⟨liftDiv w d b.yes, liftDiv w d b.no ||| flipLow w (multiples w d)⟩

theorem Holds.neg (h : Holds w b n P) : Holds w b.neg n (¬P) :=
  ⟨h.2,fun a => h.1 (Classical.byContradiction a)⟩

theorem Holds.conj (h : Holds w b n P) (g : Holds w c n Q) :
    Holds w (b.conj c) n (P ∧ Q) := by
  simp only [Holds,Band.conj,read_and,read_or] at *
  grind

theorem Holds.disj (h : Holds w b n P) (g : Holds w c n Q) :
    Holds w (b.disj c) n (P ∨ Q) := by
  simp only [Holds,Band.disj,read_and,read_or] at *
  grind

theorem Holds.meet (h : Holds w b n P) (g : Holds w c n P) :
    Holds w (b.meet c) n P :=
  ⟨fun p => read_and.mpr ⟨h.1 p,g.1 p⟩,fun p => read_and.mpr ⟨h.2 p,g.2 p⟩⟩

theorem Holds.back (hw : 0 < w) (sv : v%w = s) (hn : v ≤ n)
    (h : Holds w b (n-v) P) : Holds w (Band.back w s b) n P :=
  ⟨fun p => (read_rotate hw sv hn).mpr (h.1 p),
    fun p => (read_rotate hw sv hn).mpr (h.2 p)⟩

theorem Holds.divide (hw : 0 < w) (hd : d = 2 ∨ d = 3) (dw : d ∣ w)
    (h : Holds w b (n/d) P) : Holds w (Band.divide w d b) n (d ∣ n ∧ P) := by
  constructor
  · exact fun ⟨e,p⟩ => lift_read hw hd e (h.1 p)
  intro no
  apply read_or.mpr
  by_cases e : d ∣ n
  · exact .inl (lift_read hw hd e (h.2 (fun p => no ⟨e,p⟩)))
  exact .inr ((read_flip hw).mpr (fun m => e ((read_multiples hw (by omega) dw).mp m)))

end Band

end IMark.Long.Planes
