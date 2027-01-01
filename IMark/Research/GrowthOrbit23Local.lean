import IMark.Research.GrowthOrbit23Book
import IMark.Research.GrowthLadder23

/-!
# From certified local rules to exact game values

The external solver is used only to find the resolution proofs.
Here every input clause is proved from the true game recurrence
or one of the hypotheses on the sampled path.
-/

namespace IMark.Long.GrowthOrbit23

open GrowthSquare Tracks

/-- Three losing positions around a centre. -/
def Marked (n : Nat) :=
  value 2 3 (n-2) = 0 ∧ value 2 3 (n+2) = 0 ∧ value 2 3 (n+42) = 0

/-- Two losing positions to the left of a centre. -/
def Pair (n : Nat) := value 2 3 (n-3) = 0 ∧ value 2 3 (n-18) = 0

namespace Local

open Rank.Transfer.Check

variable {x s r t k : Nat}

def center (x r : Nat) := place x (r/11) (r%11)

def heap (x r t : Nat) := center x r + t - 90

abbrev Z (x r t : Nat) := value 2 3 (heap x r t) = 0

def env (x n : Nat) := decide (Z x ((n-1)/144) ((n-1)%144))

theorem large (hx : 96 ≤ x) (r : Nat) : 96 ≤ center x r :=
  Nat.le_trans hx (Nat.le_mul_of_pos_left _
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))))

private theorem read_atom (x r : Nat) (ht : t < 144) :
    env x (atom r t) = decide (Z x r t) := by
  unfold env atom
  rw [show (1+144*r+t-1)/144 = r by omega,show (1+144*r+t-1)%144 = t by omega]

private theorem truth (hx : 96 ≤ x) (ha : 0 < r/11) (hb : 0 < r%11) (ht : 3 ≤ t) :
    Z x r t ↔ ¬ Z x r (t-3) ∧ ¬ Z x r (t-2) ∧
      ¬ (2 ∣ t ∧ Z x (r-11) (45+t/2)) ∧ ¬ (3 ∣ t ∧ Z x (r-1) (60+t/3)) := by
  have big := large hx r
  have a : center x r = 2*center x (r-11) := by
    unfold center
    rw [show r/11 = (r-11)/11+1 by omega,show r%11 = (r-11)%11 by omega,up_two]
  have b : center x r = 3*center x (r-1) := by
    unfold center
    rw [show r%11 = (r-1)%11+1 by omega,show r/11 = (r-1)/11 by omega,up_three]
  have m : 3 ≤ heap x r t := by unfold heap; omega
  have d₂ : 2 ∣ heap x r t ↔ 2 ∣ t := by unfold heap; omega
  have d₃ : 3 ∣ heap x r t ↔ 3 ∣ t := by unfold heap; omega
  have q₂ : heap x r t / 2 = heap x (r-11) (45+t/2) := by unfold heap; omega
  have q₃ : heap x r t / 3 = heap x (r-1) (60+t/3) := by unfold heap; omega
  have gate : 0 ∈ divValues 2 3 (heap x r t) ↔
      (2 ∣ heap x r t ∧ value 2 3 (heap x r t / 2) = 0) ∨
      (3 ∣ heap x r t ∧ value 2 3 (heap x r t / 3) = 0) := by
    refine ⟨gate_cases,?_⟩
    rintro (⟨hd,hz⟩|⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩
  unfold Z
  rw [real_zero_iff (by decide) (by decide) m,
    show heap x r t-3 = heap x r (t-3) by unfold heap; omega,
    show heap x r t-2 = heap x r (t-2) by unfold heap; omega,gate,not_or,d₂,d₃,q₂,q₃]

theorem rule_ok (hx : 96 ≤ x) (r t k : Nat) : Holds (env x) (rule r t k) := by
  unfold rule
  split
  · rename_i h
    have tr := truth hx h.1 h.2.1 h.2.2.1
    have a := read_atom x r h.2.2.2
    have b := read_atom x r (show t-2 < 144 by omega)
    have c := read_atom x r (show t-3 < 144 by omega)
    have d := read_atom x (r-11) (show 45+t/2 < 144 by omega)
    have e := read_atom x (r-1) (show 60+t/3 < 144 by omega)
    dsimp only
    split
    · split <;> split <;>
        simp only [holds_union,holds_pos,holds_empty,a,b,c,d,e,decide_eq_true_eq] <;> grind
    split
    · simp only [holds_union,holds_neg,a,b,decide_eq_false_iff_not]
      grind
    split
    · simp only [holds_union,holds_neg,a,c,decide_eq_false_iff_not]
      grind
    split
    · simp only [holds_union,holds_neg,a,d,decide_eq_false_iff_not]
      grind
    split
    · simp only [holds_union,holds_neg,a,e,decide_eq_false_iff_not]
      grind
    exact holds_top
  exact holds_top

def Match (x s r : Nat) := ∀ t ∈ cols s, Z x r t

private theorem small (h : t ∈ cols s) : t < 144 := by
  unfold cols at h
  split at h <;> simp at h <;> omega

private theorem missing_ok (ts : List Nat) (all : ∀ t ∈ ts, t < 144) :
    Holds (env x) (missing ts) ↔ ¬ ∀ t ∈ ts, Z x 60 t := by
  induction ts with
  | nil => simp [missing]
  | cons t ts ih =>
    simp only [List.forall_mem_cons] at all
    rw [missing,holds_union,holds_neg,read_atom x 60 all.1,decide_eq_false_iff_not,
      ih all.2,List.forall_mem_cons]
    grind

private theorem sound (hx : 96 ≤ x) (terms : ∀ r ∈ rows s, Match x s r)
    (bad : ¬ Match x s 60) (n : Nat) : Holds (env x) (input s n) := by
  unfold input
  split
  · exact (missing_ok _ (fun _ ht => small ht)).mpr bad
  dsimp only
  split
  · rename_i h
    rw [holds_pos,read_atom x _ (small h.2.2),decide_eq_true_eq]
    exact terms _ h.2.1 _ h.2.2
  exact rule_ok hx _ _ _

theorem transfer (hx : 96 ≤ x) (hs : s ≤ 4) (terms : ∀ r ∈ rows s, Match x s r) :
    Match x s 60 := by
  apply Classical.byContradiction
  intro bad
  have v := sound hx terms bad
  rcases (show s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact impossible0 v
  · exact impossible1 v
  · exact impossible2 v
  · exact impossible3 v
  exact impossible4 v

theorem marked (hs : s < 4) (r : Nat) :
    Match x s r ↔ Marked (center x r) := by
  simp [Match,cols,show s ≠ 4 by omega,Z,heap,Marked]

theorem pair (r : Nat) : Match x 4 r ↔ Pair (center x r) := by
  simp [Match,cols,Z,heap,Pair]

theorem marked_transfer (hx : 96 ≤ x) (hs : s < 4)
    (terms : ∀ r ∈ rows s, Marked (center x r)) : Marked (center x 60) := by
  rw [← marked hs]
  exact transfer hx (by omega) fun r h => (marked hs _).mpr (terms r h)

theorem pair_transfer (hx : 96 ≤ x) (terms : ∀ r ∈ rows 4, Pair (center x r)) :
    Pair (center x 60) := by
  rw [← pair]
  exact transfer hx (by decide) fun r h => (pair _).mpr (terms r h)

end Local

end IMark.Long.GrowthOrbit23
