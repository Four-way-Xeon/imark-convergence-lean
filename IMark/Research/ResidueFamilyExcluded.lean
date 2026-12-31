import IMark.Research.ResidueFamilyWords
import IMark.Research.ResidueFamilyWindows

/-!
# Three exceptional combinations of start residue and word

Each entry below is an affine heap probe (base, stride). The two
branches following a fork correspond to the only two candidates for a
zero left by that probe. The tree alone is not trusted. The verifier
checks all listed branches, including the absence of a third choice.

For the last word the six possible start residues modulo 216 are checked
separately. The three small starts 32, 68 and 104 are checked directly.
-/

namespace IMark.Long.Triples.Words

open Rank GapCheck Verify

private def probes32 : Proof :=
  .fork [(15,12),(19,18),(17,18),(20,18),(14,18),(21,18),(33,36)] (12,18)
    (.fork [] (9,18)
      (.close [(5,6),(8,12),(9,12)])
      (.close [(8,12),(9,12)]))
    (.fork [] (8,18)
      (.close [(4,6),(5,6)])
      (.fork [] (9,18)
        (.close [(4,6),(5,6)])
        (.close [(8,12),(9,12)])))

private theorem verified32 : accepts (32,36) (15,0b110000000000001) [] probes32 = true := by
  decide +kernel

private def probes30 : Proof :=
  .close [(13,12),(11,12),(14,12),(8,12),(15,12),(19,18),(22,18),(18,18),(6,12),(5,6)]

private theorem verified30 : accepts (30,36) (17,0b10001000000000001) [] probes30 = true := by
  decide +kernel

private def probes248 : Proof :=
  .fork [(85,72),(83,72),(86,72),(80,72),(87,72),(127,108),(125,108),(128,108)] (78,72)
    (.close [(41,36),(40,36),(120,108),(61,54),(59,54),(62,54),(56,54),(19,18),(51,54),
      (50,54),(54,54)])
    (.fork [] (120,108)
      (.fork [(61,54),(59,54),(62,54),(56,54)] (108,108)
        (.fork [] (132,108)
          (.close [(44,36),(40,36),(37,36),(105,108),(35,36),(101,108),(51,54),(19,18)])
          (.close [(264,216)]))
        (.close [(110,108),(115,108)]))
      (.fork [(40,36),(37,36),(35,36),(13,12),(11,12)] (132,108)
        (.fork [] (70,72)
          (.close [(74,72),(69,72),(75,72)])
          (.fork [(71,72)] (72,72)
            (.fork [(26,24),(27,24),(21,24)] (60,72)
              (.close [(65,72)])
              (.close [(59,72),(64,72)]))
            (.close [(75,72),(23,24)])))
        (.close [(264,216)])))

private theorem verified248 : accepts (248,216) (17,0b10000000000000101) [] probes248 = true := by
  decide +kernel

private def probes284 : Proof :=
  .fork [(97,72),(95,72),(98,72),(92,72),(99,72),(145,108),(143,108)] (90,72)
    (.close [(47,36),(46,36),(138,108),(71,54)])
    (.fork [] (138,108)
      (.fork [(71,54),(46,36),(43,36),(41,36),(23,18),(38,36)] (36,36)
        (.fork [] (82,72)
          (.close [(86,72),(81,72),(87,72)])
          (.fork [] (84,72)
            (.close [(31,24),(30,24),(15,12),(26,24),(71,72),(76,72)])
            (.fork [] (76,72)
              (.close [(71,72),(25,24),(26,24)])
              (.close [(71,72),(25,24),(26,24)]))))
        (.fork [] (72,72)
          (.close [(77,72),(82,72),(86,72),(81,72),(87,72)])
          (.close [(26,24),(31,24)])))
      (.fork [(46,36),(43,36),(41,36),(23,18),(38,36)] (36,36)
        (.fork [] (82,72)
          (.close [(86,72),(81,72),(87,72)])
          (.fork [] (84,72)
            (.close [(31,24),(30,24),(15,12),(26,24),(71,72),(76,72)])
            (.fork [] (76,72)
              (.close [(71,72),(25,24),(26,24)])
              (.close [(71,72),(25,24),(26,24)]))))
        (.fork [] (72,72)
          (.close [(77,72),(82,72),(86,72),(81,72),(87,72)])
          (.close [(26,24),(31,24)]))))

private theorem verified284 : accepts (284,216) (17,0b10000000000000101) [] probes284 = true := by
  decide +kernel

private def probes320 : Proof :=
  .fork [(109,72),(107,72),(110,72),(104,72),(111,72),(163,108),(161,108),(164,108)] (102,72)
    (.close [(53,36),(52,36),(156,108),(79,54),(77,54),(80,54),(74,54),(25,18),(69,54),
      (68,54),(72,54)])
    (.fork [] (156,108)
      (.fork [(79,54),(77,54),(80,54),(74,54)] (144,108)
        (.fork [] (168,108)
          (.close [(56,36),(52,36),(49,36),(141,108),(47,36),(137,108),(69,54),(25,18)])
          (.close [(336,216)]))
        (.close [(146,108),(151,108)]))
      (.fork [(52,36),(49,36),(47,36),(17,12)] (168,108)
        (.fork [] (94,72)
          (.close [(98,72),(93,72),(99,72)])
          (.fork [(95,72)] (96,72)
            (.close [(34,24),(35,24)])
            (.close [(99,72),(31,24)])))
        (.close [(336,216)])))

private theorem verified320 : accepts (320,216) (17,0b10000000000000101) [] probes320 = true := by
  decide +kernel

private def probes140 : Proof :=
  .fork [(49,72),(47,72),(50,72),(44,72),(51,72),(73,108),(71,108)] (42,72)
    (.close [(23,36),(22,36),(66,108),(35,54)])
    (.fork [] (66,108)
      (.fork [(35,54),(22,36),(19,36),(17,36),(7,12),(5,12),(11,18),(14,36)] (24,72)
        (.close [(29,72),(34,72),(38,72),(33,72),(39,72)])
        (.close [(10,24),(14,24),(9,24),(15,24)]))
      (.fork [(22,36),(19,36),(17,36),(7,12),(5,12),(11,18),(14,36)] (24,72)
        (.close [(29,72),(34,72),(38,72),(33,72),(39,72)])
        (.close [(10,24),(14,24),(9,24),(15,24)])))

private theorem verified140 : accepts (140,216) (17,0b10000000000000101) [] probes140 = true := by
  decide +kernel

private def probes176 : Proof :=
  .fork [(61,72),(59,72),(62,72),(56,72),(63,72),(91,108),(89,108),(92,108),(86,108)] (54,72)
    (.close [(29,36),(28,36),(84,108),(43,54),(41,54),(44,54),(38,54),(13,18),(33,54),
      (32,54),(36,54)])
    (.fork [] (84,108)
      (.fork [(43,54),(41,54),(44,54),(38,54)] (72,108)
        (.fork [] (96,108)
          (.close [(32,36),(28,36),(25,36),(69,108),(23,36),(65,108),(33,54),(13,18)])
          (.close [(192,216)]))
        (.close [(74,108),(79,108)]))
      (.fork [(28,36),(80,108),(25,36),(23,36),(43,54),(13,18),(11,18)] (96,108)
        (.fork [] (46,72)
          (.close [(50,72),(45,72),(51,72)])
          (.fork [] (48,72)
            (.close [(19,24),(18,24),(9,12),(14,24),(16,24)])
            (.fork [] (40,72)
              (.fork [] (39,72)
                (.close [(37,72),(35,72),(13,24),(14,24)])
                (.fork [] (36,72)
                  (.close [(13,24),(14,24)])
                  (.fork [(13,24),(35,72),(19,36)] (54,108)
                    (.close [(59,108),(65,108),(69,108),(74,108),(70,108),(75,108)])
                    (.close [(29,54),(33,54),(38,54),(34,54),(39,54)]))))
              (.fork [(41,72)] (36,72)
                (.close [(13,24),(14,24)])
                (.fork [(13,24),(35,72),(19,36)] (54,108)
                  (.close [(59,108),(65,108),(69,108),(74,108),(70,108),(75,108)])
                  (.close [(29,54),(33,54),(38,54),(34,54),(39,54)]))))))
        (.close [(192,216)])))

private theorem verified176 : accepts (176,216) (17,0b10000000000000101) [] probes176 = true := by
  decide +kernel

private def probes212 : Proof :=
  .fork [(73,72),(71,72),(74,72),(68,72),(75,72),(109,108),(107,108)] (66,72)
    (.close [(35,36),(34,36),(102,108),(53,54)])
    (.fork [] (102,108)
      (.fork [(53,54),(34,36),(31,36),(29,36),(11,12),(17,18),(26,36)] (48,72)
        (.close [(53,72),(58,72),(62,72),(57,72),(63,72)])
        (.fork [(50,72),(55,72),(59,72)] (60,72)
          (.close [(22,24),(23,24)])
          (.close [(63,72),(19,24)])))
      (.fork [(34,36),(31,36),(29,36),(11,12),(17,18),(26,36)] (48,72)
        (.close [(53,72),(58,72),(62,72),(57,72),(63,72)])
        (.fork [(50,72),(55,72),(59,72)] (60,72)
          (.close [(22,24),(23,24)])
          (.close [(63,72),(19,24)]))))

private theorem verified212 : accepts (212,216) (17,0b10000000000000101) [] probes212 = true := by
  decide +kernel

/-- Check a candidate factor wholly inside the verified prefix. -/
def observed (a : Nat) (w : Code) : Bool :=
  (List.range w.1).all fun i => prefixBlock (a+i) == digit w i

theorem observed_iff {a : Nat} {w : Code} (ha : a+w.1 ≤ IMark.Blocks.width) :
    observed a w = true ↔ Spells a w := by
  simp only [observed, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [prefixBlock_eq (by omega : a+i < IMark.Blocks.width)]

private theorem third {a : Nat} (ha : 0 < a) (hr : a%36 = 32)
    (hs : Spells a (17,0b10000000000000101)) : False := by
  by_cases small : a < 108
  · have hz := (observed_iff (a := a) (w := (17,0b10000000000000101))
      (by unfold IMark.Blocks.width; dsimp; omega)).mpr hs
    have h : a = 32 ∨ a = 68 ∨ a = 104 := by omega
    rcases h with rfl|rfl|rfl <;> revert hz <;> decide +kernel
  have cases : a%216 = 32 ∨ a%216 = 68 ∨ a%216 = 104 ∨ a%216 = 140 ∨
      a%216 = 176 ∨ a%216 = 212 := by omega
  rcases cases with h|h|h|h|h|h
  · have he : a = atHeap (248,216) ((a-248)/216) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified248
  · have he : a = atHeap (284,216) ((a-284)/216) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified284
  · have he : a = atHeap (320,216) ((a-320)/216) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified320
  · have he : a = atHeap (140,216) ((a-140)/216) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified140
  · have he : a = atHeap (176,216) ((a-176)/216) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified176
  · have he : a = atHeap (212,216) ((a-212)/216) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified212

theorem excluded {a : Nat} {w : Code} (ha : 0 < a) (hw : w ∈ absent)
    (hs : Spells a w) : False := by
  have h := must_be_exceptional ha hw hs
  simp only [exceptional, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨hr,rfl⟩ | ⟨hr,rfl⟩) | ⟨hr,rfl⟩
  · have he : a = atHeap (32,36) (a/36) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified32
  · have he : a = atHeap (30,36) (a/36) := by simp only [atHeap]; omega
    rw [he] at hs ha
    exact impossible hs ha verified30
  · exact third ha hr hs

end IMark.Long.Triples.Words
