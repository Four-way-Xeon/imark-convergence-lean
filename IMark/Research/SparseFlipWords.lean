import IMark.Research.SparseFlip
import IMark.Research.Dictionaries

/-!
# Exact dictionary gaps from a reversed observation

The terminal phase is still distinguishable two steps after the final
output discrepancy. At the next step the two three-bit histories are
identical. This fixes the first possible right endpoint of a dictionary
occurrence. The words checked at both ends then fix the consecutive
starting positions as well.
-/

namespace IMark.Long.Sparse

open Rank

variable {a n L j r k : Nat}

private theorem star23 : Star 2 3 := Or.inr ⟨rfl,rfl⟩

private theorem last_phase (h : Flip23 a n k) {f : Nat → Nat} (hf : Follows 2 3 a f) :
    Triples.current (bit 0 f) (a+3+(n-1)) =
      Triples.phase (Triples.tag (a+3+(n-1))) (decide (f (a+2) ≠ 0)) false false := by
  have := h.valid
  have h₀ := h.clear f hf 0 (by decide)
  have h₁ := h.clear f hf 1 (by decide)
  rw [Nat.add_zero] at h₀
  rw [Triples.current,show a+3+(n-1)-3 = a+(n-1) by omega,
    show a+3+(n-1)-2 = a+n by omega,show a+3+(n-1)-1 = a+n+1 by omega]
  simp [bit,h.inverse f hf,h₀,h₁]

/-- No shorter interval contains a dictionary word, even though the
last output disagreement is followed by two further common outputs. -/
theorem Flip23.hit (h : Flip23 a n k) (L : Nat) :
    Stars.Hit23 (a+3) L ↔ n ≤ L := by
  have := h.valid
  constructor
  · intro hit
    by_cases hl : n ≤ L
    · exact hl
    have ht := (Triples.Words.hit_iff (a+3) L).mpr hit
    have h' := Triples.hit_mono ht (Nat.le_refl _) (show a+3+L ≤ a+3+(n-1) by omega)
    have hz := (guess_zero_legal star23 a).1
    have ho := (guess_legal (by decide : 0 < 2) (by decide : 2 < 3)
      (by omega : 3 ≤ a) (Nat.le_refl 1)).1
    have bad := (Triples.hit_iff_common _ a (n-1)).mp h' _ _ (zero_tracks hz) (zero_tracks ho)
    rw [last_phase h hz,last_phase h ho,guess,ite_eq_right (by omega),
      guess,ite_eq_right (by omega)] at bad
    have ne : ∀ r : Triples.Tag,
        Triples.phase r false false false ≠ Triples.phase r true false false := by
      decide +kernel
    exact False.elim (ne _ bad)
  · intro hl
    have ht := (local_iff star23 (by omega : 3 ≤ a)).mp ((h.exact L).mpr hl)
    apply (Triples.Words.hit_iff (a+3) L).mp
    apply (Triples.hit_iff_common _ a L).mpr
    intro p q hp hq
    unfold Triples.current
    rw [ht _ _ hp hq (a+3+L-3) (by omega),ht _ _ hp hq (a+3+L-2) (by omega),
      ht _ _ hp hq (a+3+L-1) (by omega)]

/-- A single start-level occurrence of one of the thirteen words. -/
def Entry23 (j : Nat) : Prop :=
  ∃ w ∈ Triples.Words.dictionary, Triples.Words.Spells j w

/-- The dictionary uses the oldest letter on the left. The certificate
stores this letter in the low bit and checks one more bit on the right. -/
def leftCode (k : Nat) : Triples.Words.Code :=
  if k = 1601 then (10,0b1000001001) else (10,0b1100000001)

/-- The first word begins at the final seed. -/
theorem Flip23.left_word (h : Flip23 a n k) :
    leftCode k ∈ Triples.Words.dictionary ∧ Triples.Words.Spells (a+2) (leftCode k) := by
  refine ⟨?_,?_⟩
  · rcases h.code with rfl|rfl <;> decide +kernel
  intro i hi
  have hk : (leftCode k).1 = 10 := by unfold leftCode; split <;> rfl
  rw [hk] at hi
  have hc : ∀ i : Fin 10, k.testBit i.val = Triples.Words.digit (leftCode k) i.val := by
    rcases h.code with rfl|rfl <;> decide +kernel
  exact (h.left i (by change i < 11; omega)).trans (hc ⟨i,hi⟩)

/-- The second word occupies the three outputs immediately after the
final disagreement. -/
theorem Flip23.right_word (h : Flip23 a n k) :
    (3,0b111) ∈ Triples.Words.dictionary ∧
    Triples.Words.Spells (a+n) (3,0b111) := by
  refine ⟨by decide +kernel,?_⟩
  intro i hi
  change i < 3 at hi
  have hc : ∀ i : Fin 3,
      (7 : Nat).testBit i.val = Triples.Words.digit (3,0b111) i.val := by
    decide +kernel
  exact (h.right _ hi).trans (hc ⟨i,hi⟩)

/-- No word starts strictly between the two displayed ones, including
words that might have ended beyond the right boundary. -/
theorem Flip23.entries (h : Flip23 a n k) :
    Entry23 (a+2) ∧ Entry23 (a+n) ∧
      ∀ j, a+2 < j → j < a+n → ¬ Entry23 j := by
  obtain ⟨hl,hl'⟩ := h.left_word
  obtain ⟨hr,hr'⟩ := h.right_word
  refine ⟨⟨_,hl,hl'⟩,⟨_,hr,hr'⟩,?_⟩
  rintro j hj ht ⟨w,hw,hs⟩
  have := h.valid
  by_cases he : j+w.1 ≤ a+n+2
  · have ne := (h.hit (n-1)).mp ⟨j,w,hw,by omega,by omega,hs⟩
    omega
  have right : Triples.Hit (Triples.letters (block 2 3 0) (a+n) 3) :=
    (Triples.Words.minimal hr hr').1
  exact (Triples.Words.minimal hw hs).2 _ _ (by omega) (by omega) (by omega) right

/-- The exact nearest length-28 reset, expressed as a search radius. -/
theorem Flip23.found (h : Flip23 a n k) (r : Nat) :
    Rank.found 2 3 (gates 2 3) a 28 r = true ↔ n-28 ≤ r := by
  have ha := h.valid
  rw [found_iff star23]
  constructor
  · rintro ⟨b,hb,hr,hs⟩
    have ag := ((reset_iff star23).mp hs).extend hb (Nat.le_refl _)
    have h' := (local_iff star23 (by omega : 3 ≤ a)).mpr
      (ag.extend (Nat.le_refl _) (by omega : b+28 ≤ a+(r+28)))
    have := (h.exact (r+28)).mp h'
    omega
  · intro hr
    have h' := h.exact.shift star23 (by omega) (k := n-28)
      (by change _ + 28 ≤ _; omega)
    have hs := (h' 28).mpr (by omega)
    exact ⟨a+(n-28),by omega,by omega,
      (reset_iff star23).mpr ((local_iff star23 (by omega)).mp hs)⟩

end IMark.Long.Sparse
