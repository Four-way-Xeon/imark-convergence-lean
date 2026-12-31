import IMark.Research.SparseFlip
import IMark.Research.Dictionaries

/-!
# The two boundary words for the seven-state dictionary

The two four-bit histories 1001 and 0001 represent the same state.
The reversed observation therefore has its first complete dictionary
occurrence one step before the histories themselves coincide.
-/

namespace IMark.Long.Sparse

open Rank

variable {a n L j : Nat} {p q : Nat → Bool}

private theorem encode {b k w : Nat} (h : Reads 1 4 b k w) (hl : L ≤ k) :
    SevenPhase.encode SevenPhase.input b L = SevenPhase.encode w.testBit 0 L := by
  induction L with
  | zero => rfl
  | succ i ih =>
    rw [SevenPhase.encode,SevenPhase.encode,ih (by omega),Nat.zero_add]
    exact congrArg (fun x : Bool => (SevenPhase.encode w.testBit 0 i <<< 1) ||| x.toNat)
      (h i (by omega))

theorem Flip14.left_word (h : Flip14 a n) :
    SevenPhase.word SevenPhase.input (a+3) 7 = (7,0b1001001) := by
  have hd : Reads 1 4 (a+3) 7 73 := h.left
  rw [SevenPhase.word,encode hd (by decide : 7 ≤ 7)]
  decide +kernel

theorem Flip14.right_word (h : Flip14 a n) :
    SevenPhase.word SevenPhase.input (a+(n-17)) 20 = (20,0b10010000000001010100) := by
  have hd : Reads 1 4 (a+(n-17)) 20 172041 := h.right
  rw [SevenPhase.word,encode hd (by decide : 20 ≤ 20)]
  decide +kernel

/-- The second bit survives the seven-state quotient. -/
private theorem second (hp : SevenPhase.valid (frame 1 p j))
    (hq : SevenPhase.valid (frame 1 q j)) (he : SevenPhase.state p j = SevenPhase.state q j) :
    p (j+1) = q (j+1) := by
  have h : ∀ a b c d e f g i : Bool, SevenPhase.valid (Rank.pack a b c d) →
      SevenPhase.valid (Rank.pack e f g i) →
      SevenPhase.label (Rank.pack a b c d) = SevenPhase.label (Rank.pack e f g i) → b = f := by
    decide +kernel
  exact h _ _ _ _ _ _ _ _ hp hq he

private theorem legal_frame (a s : Nat) (hs : s = 0 ∨ s = 8) :
    SevenPhase.valid (frame 1 (bit 0 (trial 1 4 a s)) a) = true := by
  have e (i : Nat) (hi : i < 4) : bit 0 (trial 1 4 a s) (a+i) = s.testBit i := by
    rw [bit,trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    cases s.testBit i <;> rfl
  have e₀ := e 0 (by decide)
  rw [Nat.add_zero] at e₀
  rw [frame,ite_eq_left rfl,e₀,e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  rcases hs with rfl|rfl <;> decide +kernel

/-- The earliest complete word occupies exactly n−1 gate positions,
measured from the first update. -/
theorem Flip14.hit (h : Flip14 a n) (L : Nat) :
    Stars.Hit14 (a+4) L ↔ n-1 ≤ L := by
  have ha := h.valid
  constructor
  · intro hit
    by_cases hl : n-1 ≤ L
    · exact hl
    have ht := (SevenPhase.reset_iff_dictionary _ _).mpr hit
    have h' := ht.extend (Nat.le_refl _) (show a+4+L ≤ a+4+(n-2) by omega)
    have ht₀ := (trial_legal (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ a) 0).1
    have ht₁ := (trial_legal (by decide : 0 < 1) (by decide : 1 < 4)
      (by omega : 4 ≤ a) 8).1
    obtain ⟨hp,he⟩ := SevenPhase.run_eq (zero_tracks ht₀) (Nat.le_refl a)
      (legal_frame a 0 (by decide)) (n-2)
    obtain ⟨hq,hf⟩ := SevenPhase.run_eq (zero_tracks ht₁) (Nat.le_refl a)
      (legal_frame a 8 (by decide)) (n-2)
    have eq := second hp hq (he.trans ((h' _ _).trans hf.symm))
    rw [show a+(n-2)+1 = a+(n-1) by omega] at eq
    have bad := Bool.eq_iff_iff.mp eq
    simp only [bit,decide_eq_true_eq] at bad
    have seed (s : Nat) : trial 1 4 a s (a+(4-1)) = if s.testBit 3 then 0 else 1 := by
      rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    rw [h.inverse _ ht₀,h.inverse _ ht₁,seed 0,seed 8] at bad
    exact False.elim ((by decide : ¬ ((1 : Nat) ≠ 0 ↔ (0 : Nat) ≠ 0)) bad)
  · intro hl
    refine ⟨a+(n-17),20,?_,?_,?_⟩
    · omega
    · omega
    · rw [h.right_word]
      decide +kernel

/-- A dictionary start at a specified heap. -/
def Entry14 (j : Nat) : Prop :=
  ∃ k, SevenPhase.word SevenPhase.input j k ∈ SevenPhase.dictionary

theorem Flip14.entries (h : Flip14 a n) :
    Entry14 (a+3) ∧ Entry14 (a+(n-17)) ∧
    ∀ j, a+3 < j → j < a+(n-17) → ¬ Entry14 j := by
  have ha := h.valid
  have hw : SevenPhase.word SevenPhase.input (a+(n-17)) 20 ∈ SevenPhase.dictionary := by
    rw [h.right_word]
    decide +kernel
  refine ⟨⟨7,?_⟩,⟨20,hw⟩,?_⟩
  · rw [h.left_word]
    decide +kernel
  rintro j hj ht ⟨k,hk⟩
  by_cases he : j+k ≤ a+n+2
  · have bad := (h.hit (n-2)).mp ⟨j,k,by omega,by omega,hk⟩
    omega
  have hm := (SevenPhase.minimal_iff j k).mpr hk
  have hr := ((SevenPhase.minimal_iff _ _).mpr hw).1
  exact hm.2.2 (hr.extend (by omega) (by omega))

theorem Flip14.found (h : Flip14 a n) (hn : 36 ≤ n) (r : Nat) :
    Rank.found 1 4 (gates 1 4) a 36 r = true ↔ n-36 ≤ r := by
  have ha := h.valid
  rw [found_iff SevenPhase.row]
  constructor
  · rintro ⟨b,hb,hr,hs⟩
    have ag := ((reset_iff SevenPhase.row).mp hs).extend hb (Nat.le_refl _)
    have h' := (local_iff SevenPhase.row (by omega : 4 ≤ a)).mpr
      (ag.extend (Nat.le_refl _) (by omega : b+36 ≤ a+(r+36)))
    have := (h.exact (r+36)).mp h'
    omega
  · intro hr
    have h' := h.exact.shift SevenPhase.row (by omega) (k := n-36)
      (by change _ + 36 ≤ _; omega)
    have hs := (h' 36).mpr (by omega)
    exact ⟨a+(n-36),by omega,by omega,
      (reset_iff SevenPhase.row).mpr ((local_iff SevenPhase.row (by omega)).mp hs)⟩

end IMark.Long.Sparse
