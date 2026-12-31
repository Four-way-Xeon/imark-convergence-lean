import IMark.Research.ResidueFamilyFourExclude

/-!
# The exact 39-word dictionary for the first starred row

The test uses the true zero-division bits, in chronological order.
A reset refers to the seven states of `ResidueFamilyFour`. Thus it
guarantees agreement of future zero outputs, without demanding equality
of all four already stored bits. Every dictionary word has a true
witness and is minimal. The converse is proved for every starting heap.
-/

namespace IMark.Long.SevenPhase

open Rank

variable {a b m n L K t : Nat} {w : Code} {B : Nat → Bool}

private def check (w : Code) : Bool :=
  decide (0 < w.1 ∧ w.1 ≤ 33) &&
    flat (sweep (digit w) 0 127 w.1) &&
    !flat (sweep (digit w) 0 127 (w.1-1)) &&
    !flat (sweep (digit w) 1 127 (w.1-1))

private theorem checked : dictionary.all check = true := by decide +kernel

private theorem read_sweep (h : t+L ≤ n) :
    sweep (digit (word B m n)) t 127 L = sweep B (m+t) 127 L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [sweep]
    rw [ih (by omega), digit_eq B m (by omega : t+L < n), Nat.add_assoc]

theorem lengths (hw : w ∈ dictionary) : 0 < w.1 ∧ w.1 ≤ 33 := by
  have hc := List.all_eq_true.mp checked w hw
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.1.1

/-- Exact classification. All listed words occur by `witnessed`. -/
theorem minimal_iff (m L : Nat) :
    Minimal input m L ↔ word input m L ∈ dictionary := by
  refine ⟨Search.complete,?_⟩
  intro hw
  have hl : 0 < L := (lengths hw).1
  have hc := List.all_eq_true.mp checked _ hw
  have he : (word input m L).1 = L := rfl
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', he] at hc
  rw [read_sweep (by omega : 0+L ≤ L), read_sweep (by omega : 0+(L-1) ≤ L),
    read_sweep (by omega : 1+(L-1) ≤ L), Nat.add_zero] at hc
  refine ⟨reset_iff_flat.mpr hc.1.1.2,?_,?_⟩
  · intro h
    have := reset_iff_flat.mp h
    exact Bool.false_ne_true (hc.1.2.symm.trans this)
  · intro h
    have := reset_iff_flat.mp h
    exact Bool.false_ne_true (hc.2.symm.trans this)

/-- Containing a dictionary word is necessary and sufficient for a reset. -/
theorem reset_iff_dictionary (m L : Nat) :
    Reset input m L ↔ ∃ a n, m ≤ a ∧ a+n ≤ m+L ∧ word input a n ∈ dictionary := by
  constructor
  · intro h
    obtain ⟨a,n,ha,hn,hw⟩ := h.minimal
    exact ⟨a,n,ha,hn,(minimal_iff _ _).mp hw⟩
  · rintro ⟨a,n,ha,hn,hw⟩
    exact ((minimal_iff _ _).mpr hw).1.extend ha hn

theorem short (h : Reset input m L) :
    ∃ a n, m ≤ a ∧ a+n ≤ m+L ∧ n ≤ 33 ∧ Reset input a n := by
  obtain ⟨a,n,ha,hn,hw⟩ := (reset_iff_dictionary _ _).mp h
  exact ⟨a,n,ha,hn,(lengths hw).2,((minimal_iff _ _).mpr hw).1⟩

/-- The length bound of 33 cannot be decreased for this seven-state
reset test. This is a word length, not a convergence-time bound. -/
theorem sharp33 : ∃ m, Minimal input m 33 := by
  have hm : (33,0b100000000100010100010101000000100) ∈ dictionary := by decide +kernel
  obtain ⟨m,he⟩ := witnessed hm
  exact ⟨m,(minimal_iff _ _).mpr (by rw [show word input m 33 =
    (33,0b100000000100010100010101000000100) from he]; exact hm)⟩

def Frequent (L : Nat) : Prop :=
  ∀ a, ∃ b n, a+4 ≤ b ∧ b+n ≤ a+4+L ∧ word input b n ∈ dictionary

theorem frequent_iff (L : Nat) : Frequent L ↔ Recurring input L :=
  forall_congr' fun a => (reset_iff_dictionary (a+4) L).symm

theorem necessary (h : PaperBound 1 4 K) : Frequent K :=
  (frequent_iff _).mpr (recurring_of_sync (zero_of_bound row h))

theorem sufficient (h : Frequent L) : PaperBound 1 4 (2*L+217) := by
  have he := bound_of_zero14 (sync_of_recurring ((frequent_iff L).mp h))
  rwa [show 2*(L+6)+205 = 2*L+217 by omega] at he

theorem paperBound_iff_dictionary :
    (∃ c, PaperBound 1 4 c) ↔ ∃ L, Frequent L := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,necessary h⟩
  · rintro ⟨_,h⟩
    exact ⟨_,sufficient h⟩

/-- An alternative using a single fixed length. -/
def ZeroGaps (K : Nat) : Prop :=
  ∀ a, ∃ b, a+4 ≤ b ∧ b ≤ a+4+K ∧ Reset input b 33

theorem zeroGaps_iff (K : Nat) : ZeroGaps K ↔ Recurring input (K+33) := by
  constructor
  · intro h a
    obtain ⟨b,hb,hl,hw⟩ := h a
    exact hw.extend hb (by omega)
  · intro h a
    obtain ⟨b,n,hb,hl,hn,ht⟩ := short (h a)
    exact ⟨min b (a+4+K), by omega, by omega, ht.extend (by omega) (by omega)⟩

theorem zero_windows_necessary (h : PaperBound 1 4 K) : ZeroGaps (K-33) := by
  have hs := zero_of_bound row h
  have hl := zero_sync_lower row hs
  rw [zeroGaps_iff, Nat.sub_add_cancel (by omega : 33 ≤ K)]
  exact recurring_of_sync hs

theorem zero_windows_sufficient (h : ZeroGaps K) : PaperBound 1 4 (2*K+283) := by
  have he := sufficient ((frequent_iff _).mpr ((zeroGaps_iff _).mp h))
  rwa [show 2*(K+33)+217 = 2*K+283 by omega] at he

theorem paperBound_iff_zero_windows :
    (∃ c, PaperBound 1 4 c) ↔ ∃ K, ZeroGaps K := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,zero_windows_necessary h⟩
  · rintro ⟨_,h⟩
    exact ⟨_,zero_windows_sufficient h⟩

end IMark.Long.SevenPhase
