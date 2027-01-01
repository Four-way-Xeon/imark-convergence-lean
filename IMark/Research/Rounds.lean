import IMark.Research.SparseGenerate

/-!
# Seeing all five residues need not synchronize a prediction

A round contains a losing heap in every residue class modulo five,
together with a losing heap d positions before it. For d = 0 this
asks just for single losing heaps. All endpoints are inclusive.

The all-zero legal guess still misses a true zero after each of the
rounds below. These are finite counterexamples to short reset tests.
They do not exclude a criterion using more rounds or larger margins.
-/

namespace IMark.Long.Rounds

open Sparse

variable {u v d a b i n x m : Nat}

/-- Include both members of the pair in the indicated interval. -/
def Round (u v d a b : Nat) : Prop :=
  ∀ r, r < 5 → ∃ m, a+d ≤ m ∧ m ≤ b ∧ m%5 = r ∧
    value u v (m-d) = 0 ∧ value u v m = 0

def Miss (u v a b : Nat) : Prop :=
  Legal u v a (guess u v a 0) ∧ value u v b = 0 ∧ guess u v a 0 b ≠ 0

/-- A correct permanent tail beginning anywhere up to b would
include b itself. -/
theorem Miss.late (h : Miss u v a b) :
    ¬ ∃ t, t ≤ b ∧ ∀ k, t ≤ k → (guess u v a 0 k = 0 ↔ value u v k = 0) := by
  rintro ⟨t,ht,ok⟩
  exact h.2.2 ((ok b ht).mpr h.2.1)

private def hit (p : Window) (m : Nat) :=
  decide (p.start ≤ m ∧ m < p.start+p.size) && p.bits.testBit (m-p.start)

private theorem hit_sound {p : Window} (hp : Known u v p) (h : hit p m = true) :
    value u v m = 0 := by
  simp only [hit, Bool.and_eq_true, decide_eq_true_eq] at h
  have q := (hp (m-p.start) (by omega)).mp h.2
  rwa [Nat.add_sub_of_le h.1.1] at q

private def roundOK (p : Window) (d a b : Nat) (w : List Nat) :=
  (List.range 5).all fun r =>
    let m := w[r]?.getD 0
    decide (a+d ≤ m ∧ m ≤ b ∧ m%5 = r) && hit p (m-d) && hit p m

private theorem rounds {p : Window} (hp : Known u v p) (w : List Nat)
    (ok : roundOK p d a b w = true) : Round u v d a b := by
  intro r hr
  have h := List.all_eq_true.mp ok r (List.mem_range.mpr hr)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.1.1.1, h.1.1.2.1, h.1.1.2.2, hit_sound hp h.1.2, hit_sound hp h.2⟩

private def missOK (u v a n : Nat) (ls : List Line) (x : Nat) :=
  let s := a-a%6
  let w := n+a%6
  let p := get ls 0
  let q := get ls 1
  checked u v ls && covers s w 2 p && covers s w 3 q &&
    runOK u v n (signals s w p q >>> (a%6)) x &&
    (List.range v).all (fun i => x.testBit i) && !x.testBit (n-1)

/-- The prediction takes its division inputs from two verified
quotient windows. An independent window verifies the actual loss. -/
private theorem missed {p : Window} (hp : Known u v p) (data : List Line × Nat × Nat)
    (hu : 0 < u) (hv : u < v) (ha : v ≤ a) (hl : 6 ≤ a) (hn : 0 < n)
    (hb : a+(n-1) = b) (hz : hit p b = true)
    (ok : missOK u v a n data.1 data.2.1 = true) : Miss u v a b := by
  simp only [missOK, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨book, two⟩,three⟩,run⟩,initial⟩,stop⟩ := ok
  have rows := incoming (by omega) (by omega)
    (checked_sound hu hv book 0) (checked_sound hu hv book 1) two three
  have hd : Gates u v a n (signals (a-a%6) (n+a%6) (get data.1 0) (get data.1 1)
      >>> (a%6)) := by
    intro k hk
    rw [Nat.testBit_shiftRight, rows _ (by omega), show a-a%6+(a%6+k) = a+k by omega]
  have guess_ok := guess_legal hu hv ha (by decide : 0 ≤ 1)
  refine ⟨guess_ok,hit_sound hp hz,?_⟩
  rw [← hb]
  intro err
  have seed : ∀ j, j < v →
      (data.2.1.testBit (0+j) = true ↔ guess u v a 0 (a+(0+j)) = 0) := by
    intro j hj
    rw [Nat.zero_add, guess, ite_eq_right (by omega)]
    exact iff_of_true (List.all_eq_true.mp initial j (List.mem_range.mpr hj)) rfl
  have q := (run_sound hu hv hd run guess_ok.1 seed
    (show n-1 < n by omega) (Nat.zero_le _)).mpr err
  simp_all

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem first :
    Miss 1 4 1719519 1725916 ∧
    Round 1 4 2 1722043 1722313 ∧
    Round 1 4 2 1720739 1721599 ∧
    Round 1 4 2 1721600 1724696 := by
  let book := (sparse% 1 4 from 3439038 length 12796 seeds 0,0).1
  have verified : checked 1 4 book = true := by unfold book; decide +kernel
  have hp := checked_sound (by decide : 0 < 1) (by decide : 1 < 4) verified 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply missed (a := 1719519) (n := 6398) hp
      (sparse% 1 4 from 1719519 length 6398 seeds 15,0)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    · unfold book; decide +kernel
    · decide +kernel
  · apply rounds hp [1722045,1722211,1722052,1722313,1722204]
    unfold book; decide +kernel
  · apply rounds hp [1720770,1720741,1720777,1720753,1721599]
    unfold book; decide +kernel
  · apply rounds hp [1721755,1722211,1721607,1722313,1721779]
    unfold book; decide +kernel

theorem second :
    Miss 2 3 146987072 146988504 ∧
    Round 2 3 1 146987372 146988204 := by
  let book := (sparse% 2 3 from 293974144 length 2866 seeds 0,0).1
  have verified : checked 2 3 book = true := by unfold book; decide +kernel
  have hp := checked_sound (by decide : 0 < 2) (by decide : 2 < 3) verified 0
  refine ⟨?_, ?_⟩
  · apply missed (a := 146987072) (n := 1433) hp
      (sparse% 2 3 from 146987072 length 1433 seeds 7,0)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    · unfold book; decide +kernel
    · decide +kernel
  · apply rounds hp [146988140,146987786,146987377,146987513,146988204]
    unfold book; decide +kernel

theorem single :
    Miss 2 3 196857460 196860100 ∧
    Round 2 3 0 196857717 196858403 ∧
    Round 2 3 0 196858404 196858727 ∧
    Round 2 3 0 196858728 196859843 := by
  let book := (sparse% 2 3 from 393714920 length 5282 seeds 0,0).1
  have verified : checked 2 3 book = true := by unfold book; decide +kernel
  have hp := checked_sound (by decide : 0 < 2) (by decide : 2 < 3) verified 0
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply missed (a := 196857460) (n := 2641) hp
      (sparse% 2 3 from 196857460 length 2641 seeds 7,0)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl
    · unfold book; decide +kernel
    · decide +kernel
  · apply rounds hp [196857720,196857721,196858097,196858403,196858369]
    unfold book; decide +kernel
  · apply rounds hp [196858410,196858421,196858727,196858583,196858404]
    unfold book; decide +kernel
  · apply rounds hp [196858740,196858731,196858732,196859843,196858909]
    unfold book; decide +kernel

end IMark.Long.Rounds
