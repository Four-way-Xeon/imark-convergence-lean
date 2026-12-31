import IMark.Research.ResidueFamilyFourDictionary
import IMark.Research.ResidueFamilyDictionary
import IMark.Research.SparseIntervals
import IMark.Research.Transfer14Delay

/-!
# Two finite dictionaries and two long intervals missing every entry

Intervals are half open. The game supplies the blocking words through
its true division values. Each reset must lie entirely inside the
indicated interval. The two large omissions below are finite theorems.
-/

namespace IMark.Long.Stars

open Rank

variable {u v a b L n r : Nat} {p q : Nat → Bool}

/-- A local event in the first game's true blocking sequence. -/
def Hit14 (b L : Nat) : Prop :=
  ∃ j k, b ≤ j ∧ j+k ≤ b+L ∧ SevenPhase.word SevenPhase.input j k ∈ SevenPhase.dictionary

/-- The analogous event for the second game. -/
def Hit23 (b L : Nat) : Prop :=
  ∃ j w, w ∈ Triples.Words.dictionary ∧ b ≤ j ∧ j+w.1 ≤ b+L ∧ Triples.Words.Spells j w

theorem dictionary14 :
    (∃ c, PaperBound 1 4 c) ↔ ∃ L, ∀ a, Hit14 (a+4) L :=
  SevenPhase.paperBound_iff_dictionary

theorem dictionary23 :
    (∃ c, PaperBound 2 3 c) ↔ ∃ L, ∀ a, Hit23 (a+3) L :=
  Triples.Words.paperBound_iff_dictionary

theorem of_dictionary14 (h : ∀ a, Hit14 (a+4) L) : PaperBound 1 4 (L+499) := by
  have hs := SevenPhase.sync_of_recurring ((SevenPhase.frequent_iff L).mp h)
  exact bound_of_zero14_tight hs

theorem of_dictionary23 (h : ∀ a, Hit23 (a+3) L) : PaperBound 2 3 (2*L+691) :=
  Triples.Words.sufficient h

private theorem splitPair (g : Star u v) (h : Sparse.Jump u v a n r) :
    ∃ p q, Tracks u v a (block u v 0) p ∧ Tracks u v a (block u v 0) q ∧
      p (a+(n-1)) ≠ q (a+(n-1)) := by
  have hf := (guess_zero_legal g a).1
  have hz : guess u v a 0 (a+(n-1)) = 0 := by
    rw [h.profile.echo _ hf, guess, ite_eq_right (by have := g.pos; omega)]
  refine ⟨_,_,zero_tracks hf,zero_tracks (real_follows g.pos.1 g.pos.2 a),?_⟩
  simp [bit,hz,h.nonzero]

private theorem omitted14 (hp : Tracks 1 4 a SevenPhase.input p)
    (hq : Tracks 1 4 a SevenPhase.input q)
    (ne : p (a+3+L+3) ≠ q (a+3+L+3)) : ¬ Hit14 (a+7) L := by
  intro h
  have reset := (SevenPhase.reset_iff_dictionary (a+7) L).mpr h
  obtain ⟨hv,he⟩ := SevenPhase.run_eq hp (b := a+3) (by omega)
    (SevenPhase.valid_after hp (by omega)) L
  obtain ⟨hw,ht⟩ := SevenPhase.run_eq hq (b := a+3) (by omega)
    (SevenPhase.valid_after hq (by omega)) L
  apply ne
  rw [← SevenPhase.last_eq hv, ← SevenPhase.last_eq hw, he, ht]
  exact congrArg SevenPhase.bitNow (reset _ _)

private theorem omitted23 (hp : Tracks 2 3 a (block 2 3 0) p)
    (hq : Tracks 2 3 a (block 2 3 0) q)
    (ne : p (a+3+L) ≠ q (a+3+L)) : ¬ Hit23 (a+3) L := by
  intro h
  have hit := (Triples.Words.hit_iff (a+3) L).mpr h
  have eq := (Triples.hit_iff_common _ a L).mp hit p q hp hq
  apply ne
  rw [(Triples.current_step hp (by omega : a+3 ≤ a+3+L)).1,
    (Triples.current_step hq (by omega : a+3 ≤ a+3+L)).1, eq]

/-- No occurrence of any one of the 39 words fits in this interval. -/
theorem omission14 : ¬ Hit14 492988955489617 1271744 := by
  obtain ⟨_,_,hp,hq,ne⟩ := splitPair (Or.inl ⟨rfl,rfl⟩) Sparse.jump14
  exact omitted14 (L := 1271744) hp hq ne

/-- No occurrence of any one of the 13 words fits in this interval. -/
theorem omission23 : ¬ Hit23 3837374547 1146436 := by
  obtain ⟨_,_,hp,hq,ne⟩ := splitPair (Or.inr ⟨rfl,rfl⟩) Sparse.jump23
  exact omitted23 (L := 1146436) hp hq ne

end IMark.Long.Stars
