import IMark.Research.OneBitColumns

/-!
# Reading the exact first successful delay from two short masks

The first mask records which restarts tell the two classes apart.
The second mask records whether the classes differ on each heap in
a terminal segment. A bitwise intersection tests sixty starts.
-/

namespace IMark.Long.OneBit.Batch

open Rank

variable {u v b a n ds ref later threshold d j : Nat} {z : Kind} {box : Box}

/-- The two traces were distinct somewhere after all the short tests.
Only the right end of their disagreement word needs to be stored. -/
def EndWord (u v b threshold later : Nat) : Prop :=
  ∃ (p q : Nat → Bool) (a n : Nat),
    Tracks u v a (gates u v) p ∧ Tracks u v a (gates u v) q ∧
    a ≤ b ∧ b+95 ≤ n ∧ p n ≠ q n ∧
    ∀ i, later.testBit i = true ↔ p (b+threshold+i) ≠ q (b+threshold+i)

def accepts (box : Box) (later : Nat) (z : Kind) (i : Nat) : Bool :=
  ((box.early z &&& (later >>> i)) % 2^60) == 0

private theorem blank (x : Nat) : x % 2^60 = 0 ↔ ∀ i, i < 60 → x.testBit i ≠ true := by
  constructor
  · intro eq i hi ne
    have t := congrArg (fun w : Nat => w.testBit i) eq
    change (x % 2^60).testBit i = (0 : Nat).testBit i at t
    rw [Nat.testBit_mod_two_pow] at t
    simp [hi,ne] at t
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases hi : i < 60
  · simpa [hi] using h i hi
  simp [hi]

theorem accepts_iff (g : Star u v) (front : box.Valid u v b)
    (back : EndWord u v b threshold later) (ht : 36 ≤ threshold) (i : Nat) :
    accepts box later z i = true ↔ Success u v b (threshold+i) z := by
  obtain ⟨p,q,a,n,hp,hq,ha,hn,off,tail⟩ := back
  rw [accepts,beq_iff_eq,blank,Success]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [Nat.testBit_and,Nat.testBit_shiftRight,ne_eq,Bool.and_eq_true,
    front.early g hj,tail,show b+threshold+(i+j) = b+j+(threshold+i) by omega,
    ← factor g hp hq (by omega) (by omega) off (by omega)]
  exact Classical.not_not

/-- First, not necessarily permanent, success among delays at least 36. -/
def First (u v b d : Nat) (z : Kind) :=
  36 ≤ d ∧ Success u v b d z ∧ ∀ e, 36 ≤ e → e < d → Miss u v b e z

def scans (box : Box) (later : Nat) (z : Kind) (delta : Nat) :=
  accepts box later z delta && (List.range delta).all fun i => !accepts box later z i

theorem first (g : Star u v) (front : box.Valid u v b)
    (back : EndWord u v b threshold later) (ht : 36 ≤ threshold)
    (fail : ∀ e, 36 ≤ e → e < threshold → Miss u v b e z)
    (le : threshold ≤ d) (test : scans box later z (d-threshold) = true) :
    First u v b d z := by
  rw [scans,Bool.and_eq_true,accepts_iff g front back ht,Nat.add_sub_cancel' le] at test
  refine ⟨by omega,test.1,?_⟩
  intro e large small
  by_cases early : e < threshold
  · exact fail _ large early
  have atIndex := List.all_eq_true.mp test.2 (e-threshold) (List.mem_range.mpr (by omega))
  apply miss_iff.mpr
  intro yes
  have passed := (accepts_iff (z := z) g front back ht (e-threshold)).mpr
    (by rwa [Nat.add_sub_cancel' (Nat.le_of_not_lt early)])
  simp [passed] at atIndex

theorem First.sharp (reading : First u v b d z) (hb : v ≤ b)
    (hd : 36 ≤ n) (h : All z u v n) : d ≤ n := by
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨j,_,ne⟩ := reading.2.2 n hd lt
  exact ne (h _ (by omega))

end IMark.Long.OneBit.Batch
