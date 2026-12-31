import IMark.Research.ResidueFamilyFourTable
import IMark.Research.SparseGenerate
import IMark.LongGenerate

/-!
# Witnessing the seven-state reset words

The short examples use a common prefix. The remaining eight examples
use separate, independently verified sparse quotient graphs.
-/

namespace IMark.Long.SevenPhase

open Rank IMark.Blocks

variable {a L i m : Nat} {w : Code} {B C : Nat → Bool}

theorem encode_congr (h : ∀ i, i < L → B (a+i) = C i) :
    encode B a L = encode C 0 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [encode, Nat.zero_add]
    rw [ih (fun i hi => h i (by omega)), h _ (by omega)]

private theorem by_bits {x : Nat} (hs : Sparse.Gates 1 4 a w.1 x)
    (he : encode x.testBit 0 w.1 = w.2) : word input a w.1 = w := by
  refine Prod.ext ?_ ?_
  · rfl
  change encode input a w.1 = w.2
  rw [← he]
  apply encode_congr
  intro j hj
  apply Bool.eq_iff_iff.mpr
  simpa [input, block] using (hs j hj).symm

private def seed := witness% 1 4 from 124186 length 23
private def plane (i : Nat) := seed.1[i]?.getD 0

private theorem valid_plane : prefixOK 1 4 2 plane = true := by decide +kernel

private def near (a : Nat) (w : Code) : Bool :=
  decide (w.1 ≤ width ∧ a+w.1 ≤ 2*(width*2)) &&
    encode (read (divide plane) a).testBit 0 w.1 == w.2

private theorem near_sound (h : near a w = true) : word input a w.1 = w := by
  simp only [near, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine by_bits ?_ h.2
  intro i hi
  exact read_divisions (by decide) (by decide) (by decide) valid_plane (by omega) (by omega)

private def sparse_ok (a : Nat) (w : Code) (ls : List Sparse.Line) : Bool :=
  let b := a-a%6
  let n := w.1+a%6
  let p := Sparse.get ls 0
  let q := Sparse.get ls 1
  Sparse.checked 1 4 ls && Sparse.covers b n 2 p && Sparse.covers b n 3 q &&
    encode (Sparse.signals b n p q >>> (a%6)).testBit 0 w.1 == w.2

private theorem sparse_sound (ha : 6 ≤ a) (data : List Sparse.Line × Nat × Nat)
    (h : sparse_ok a w data.1 = true) : word input a w.1 = w := by
  simp only [sparse_ok, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs,hp⟩,hq⟩,he⟩ := h
  have ht := Sparse.incoming (by omega) (by omega)
    (Sparse.checked_sound (by decide) (by decide) hs 0)
    (Sparse.checked_sound (by decide) (by decide) hs 1) hp hq
  refine by_bits ?_ he
  intro i hi
  rw [Nat.testBit_shiftRight, ht _ (by omega), show a-a%6+(a%6+i) = a+i by omega]

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private theorem far0 : word input 1657958 15 = (15,0b100000000000110) := by
  apply sparse_sound (w := (15,0b100000000000110)) (by decide)
    (sparse% 1 4 from 1657958 length 15 seeds 0,0)
  decide +kernel

private theorem far1 : word input 739262 22 = (22,0b1000001000101000000100) := by
  apply sparse_sound (w := (22,0b1000001000101000000100)) (by decide)
    (sparse% 1 4 from 739262 length 22 seeds 0,0)
  decide +kernel

private theorem far2 : word input 26546034 25 = (25,0b1000000000001000101000100) := by
  apply sparse_sound (w := (25,0b1000000000001000101000100)) (by decide)
    (sparse% 1 4 from 26546034 length 25 seeds 0,0)
  decide +kernel

private theorem far3 : word input 76259280 25 = (25,0b1000001000101000101000100) := by
  apply sparse_sound (w := (25,0b1000001000101000101000100)) (by decide)
    (sparse% 1 4 from 76259280 length 25 seeds 0,0)
  decide +kernel

private theorem far4 : word input 1534314 27 = (27,0b100000000000100010100000001) := by
  apply sparse_sound (w := (27,0b100000000000100010100000001)) (by decide)
    (sparse% 1 4 from 1534314 length 27 seeds 0,0)
  decide +kernel

private theorem far5 : word input 3278928 27 = (27,0b100000100010100010101000001) := by
  apply sparse_sound (w := (27,0b100000100010100010101000001)) (by decide)
    (sparse% 1 4 from 3278928 length 27 seeds 0,0)
  decide +kernel

private theorem far6 : word input 39226134 27 = (27,0b100010000100001000101000001) := by
  apply sparse_sound (w := (27,0b100010000100001000101000001)) (by decide)
    (sparse% 1 4 from 39226134 length 27 seeds 0,0)
  decide +kernel

private theorem far7 : word input 38815335 33 = (33,0b100000000100010100010101000000100) := by
  apply sparse_sound (w := (33,0b100000000100010100010101000000100)) (by decide)
    (sparse% 1 4 from 38815335 length 33 seeds 0,0)
  decide +kernel

private def distant : List (Nat × Code) :=
  [(1657958,(15,0b100000000000110)),
   (739262,(22,0b1000001000101000000100)),
   (26546034,(25,0b1000000000001000101000100)),
   (76259280,(25,0b1000001000101000101000100)),
   (1534314,(27,0b100000000000100010100000001)),
   (3278928,(27,0b100000100010100010101000001)),
   (39226134,(27,0b100010000100001000101000001)),
   (38815335,(33,0b100000000100010100010101000000100))]

private theorem sample_check : examples.all (fun e =>
    distant.contains e || near e.1 e.2) = true := by decide +kernel

theorem witnessed (hw : w ∈ dictionary) :
    ∃ a, word input a w.1 = w := by
  obtain ⟨⟨a,v⟩,he,hv⟩ := List.mem_map.mp hw
  change v = w at hv
  subst v
  refine ⟨a,?_⟩
  have hs := List.all_eq_true.mp sample_check (a,w) he
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hs
  rcases hs with hd | hn
  · simp only [distant, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
    rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact far0
    · exact far1
    · exact far2
    · exact far3
    · exact far4
    · exact far5
    · exact far6
    · exact far7
  · exact near_sound hn

/-! ## Starts before the quotient search -/

private def earlyBit (i : Nat) := (0x110461804510c30144130c45124c10540120c450 : Nat).testBit i

private theorem early_eq (hi : i < 160) : input i = earlyBit i := by
  have he : ∀ n : Fin 160,
      (read (divide plane) 0).testBit n.val = earlyBit n.val := by decide +kernel
  have hs := read_divisions (a := 0) (i := i) (by decide) (by decide) (by decide)
    valid_plane (by unfold width; omega) (by unfold width; omega)
  apply Bool.eq_iff_iff.mpr
  rw [← he ⟨i,hi⟩]
  simpa [input, block] using hs.symm

private theorem early_sweep (hl : m+L ≤ 160) :
    sweep input m 127 L = sweep earlyBit m 127 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [sweep]
    rw [ih (by omega),early_eq (by omega : m+L < 160)]

private theorem early_word (hl : m+L ≤ 160) :
    word input m L = word earlyBit m L := by
  unfold word
  congr 1
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [encode]
    rw [ih (by omega),early_eq (by omega : m+L < 160)]

private theorem early_verified : ∀ a : Fin 108,
    (flat (sweep earlyBit a.val 127 21) = true ∨
      sweep earlyBit a.val 127 21 = sweep earlyBit (a.val+1) 127 20) ∧
    ∀ n : Fin 22, flat (sweep earlyBit a.val 127 n.val) = true →
      flat (sweep earlyBit a.val 127 (n.val-1)) = false →
      flat (sweep earlyBit (a.val+1) 127 (n.val-1)) = false →
      word earlyBit a.val n.val ∈ dictionary := by
  decide +kernel

theorem early (hm : m < 108) (h : Minimal input m L) :
    word input m L ∈ dictionary := by
  have hs := early_verified ⟨m,hm⟩
  have hl : L ≤ 21 := by
    by_cases he : 21 < L
    · have hf := h.continues he
      have hd := h.separate (k := 20) (by omega)
      rw [early_sweep (by omega)] at hf
      rw [early_sweep (by omega), early_sweep (by omega)] at hd
      rcases hs.1 with eq | eq
      · exact False.elim (Bool.false_ne_true (hf.symm.trans eq))
      · exact False.elim (hd eq)
    omega
  rw [early_word (by omega)]
  apply hs.2 ⟨L, by omega⟩
  · rw [← early_sweep (by omega)]
    exact reset_iff_flat.mp h.1
  · rw [← early_sweep (by omega)]
    exact Bool.eq_false_iff.mpr (fun he => h.2.1 (reset_iff_flat.mpr he))
  · rw [← early_sweep (by omega)]
    exact Bool.eq_false_iff.mpr (fun he => h.2.2 (reset_iff_flat.mpr he))

end IMark.Long.SevenPhase
