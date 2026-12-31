import IMark.Research.ResidueFamilyFourExamples
import IMark.Research.ResidueFamilyWords

/-!
# Excluding all extra candidates for the seven-state word search

For starts at least 108 the first probe list uses the representative
`108+r` for residue `r` modulo 36. Two combinations require splitting the
residue class modulo 72. All four resulting certificates are below.
Smaller starts are handled directly by `SevenPhase.early`.
-/

namespace IMark.Long.SevenPhase

open Triples.GapCheck Triples.Words.Verify

namespace Search

private def common (r : Nat) : Proof :=
  let a := 108+r
  let p := a/2
  let q := a/3
  let s := a/6
  .close [(a+10,36), (a+12,36), (a+13,36), (a+15,36), (a+16,36), (a+17,36), (a+18,36),
          (a+20,36), (a+23,36), (a+26,36), (a+28,36), (p+2,18), (p+3,18), (p+4,18),
          (p+6,18), (p+7,18), (p+8,18), (p+10,18), (p+11,18), (p+12,18), (p+13,18),
          (q+1,12), (q+3,12), (q+4,12), (q+5,12), (q+6,12), (q+9,12), (s+4,6),
          (a,36), (a+6,36), (a+10,36), (a+14,36), (a+16,36), (a+21,36), (p+1,18),
          (p+2,18), (p+3,18), (p+5,18), (q+2,12), (q+3,12), (s+2,6), (s+3,6),
          (s+1,6)]

private def special (r : Nat) (w : Code) : Bool :=
  (r == 34 && w == (23,0b10000000101000101000100)) ||
  (r == 22 && w == (30,0b100010001010001010000000001001))

set_option maxHeartbeats 6000000 in
private theorem sweep_checked : ∀ r : Fin 36, (extra r.val).all (fun w =>
    special r.val w || acceptsFor 1 4 (108+r.val,36) w [] (common r.val)) = true := by
  decide +kernel

private def probes178 : Proof :=
  .fork [(61,24),(65,24),(91,36),(178,72),(186,72),(194,72),(96,36),(32,12),(85,36),
    (83,36),(86,36),(31,12),(78,36),(77,36),(73,36),(27,12)] (54,24)
    (.fork [] (72,36)
      (.fork [] (24,12)
        (.close [(23,12),(67,36),(65,36),(68,36),(19,12),(37,18),(33,18),(59,36),(57,36),
          (49,36),(25,18),(11,6)])
        (.close [(37,18),(67,36),(68,36)]))
      (.close [(24,12),(23,12),(39,18),(11,6),(10,6),(12,6),(15,6)]))
    (.close [(25,12),(24,12),(26,12)])

private theorem checked178 :
    acceptsFor 1 4 (178,72) (23,0b10000000101000101000100) [] probes178 = true := by
  decide +kernel

private def probes142 : Proof :=
  .close [(53,24),(73,36),(142,72),(150,72),(158,72),(78,36),(26,12),(67,36),(65,36),
    (68,36),(25,12),(60,36),(59,36),(33,18),(31,18),(13,6)]

private theorem checked142 :
    acceptsFor 1 4 (142,72) (23,0b10000000101000101000100) [] probes142 = true := by
  decide +kernel

private def probes166 : Proof :=
  .close [(93,36),(95,36),(90,36),(94,36),(166,72),(86,36),(82,36),(81,36),(77,36),
    (41,18),(76,36),(174,72),(29,12),(72,36),(71,36),(67,36),(25,12)]

private theorem checked166 :
    acceptsFor 1 4 (166,72) (30,0b100010001010001010000000001001) [] probes166 = true := by
  decide +kernel

private def probes130 : Proof :=
  .close [(75,36),(77,36),(72,36),(76,36),(35,18),(130,72),(68,36),(63,36),(64,36)]

private theorem checked130 :
    acceptsFor 1 4 (130,72) (30,0b100010001010001010000000001001) [] probes130 = true := by
  decide +kernel

private theorem impossible {m L : Nat} (hm : 108 ≤ m)
    (h : word input m L ∈ extra (m%36)) : False := by
  have hs : Triples.Words.SpellsFor 1 4 m (word input m L) :=
    fun i hi => (digit_eq input m (L := L) hi).symm
  have ha : 0 < m := by omega
  have test := List.all_eq_true.mp (sweep_checked ⟨m%36,by omega⟩) _ h
  rcases Bool.or_eq_true_iff.mp test with ht | ht
  · simp only [special, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨hr,hw⟩ | ⟨hr,hw⟩
    · rw [hw] at hs
      rcases (show m%72 = 34 ∨ m%72 = 70 by omega) with h | h
      · have he : m = atHeap (178,72) ((m-178)/72) := by simp only [atHeap]; omega
        rw [he] at hs ha
        exact impossibleFor (by decide) (by decide) hs ha checked178
      · have he : m = atHeap (142,72) ((m-142)/72) := by simp only [atHeap]; omega
        rw [he] at hs ha
        exact impossibleFor (by decide) (by decide) hs ha checked142
    · rw [hw] at hs
      rcases (show m%72 = 22 ∨ m%72 = 58 by omega) with h | h
      · have he : m = atHeap (166,72) ((m-166)/72) := by simp only [atHeap]; omega
        rw [he] at hs ha
        exact impossibleFor (by decide) (by decide) hs ha checked166
      · have he : m = atHeap (130,72) ((m-130)/72) := by simp only [atHeap]; omega
        rw [he] at hs ha
        exact impossibleFor (by decide) (by decide) hs ha checked130
  · have he : m = atHeap (108+m%36,36) ((m-108)/36) := by simp only [atHeap]; omega
    have heq : Triples.Words.SpellsFor 1 4 (atHeap (108+m%36,36) ((m-108)/36))
        (word input m L) := by rwa [← he]
    have hp : 0 < atHeap (108+m%36,36) ((m-108)/36) := by rwa [← he]
    exact impossibleFor (by decide) (by decide) heq hp ht

theorem complete {m L : Nat} (h : Minimal input m L) : word input m L ∈ dictionary := by
  by_cases hm : m < 108
  · exact early hm h
  exact (candidates (by omega) h).resolve_right (impossible (by omega : 108 ≤ m))

end Search
end IMark.Long.SevenPhase
