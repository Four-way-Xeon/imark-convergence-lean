import IMark.Research.ResidueFamilyExcluded
import IMark.Research.ResidueFamilyZero

/-!
# Exactly thirteen minimal phase-reset words on the real zero layer

A one marks a heap with a zero division option. Words are displayed in
chronological order. Minimality is by contiguous subinterval and refers to
the common phase, i.e. identical future outputs. The three already written
bits need not yet agree.

A witness for each word is checked against the genuine game. Completeness
uses the 17-heap theorem and the negative certificates in
`ResidueFamilyExcluded`. No extrapolation from samples is involved.
-/

namespace IMark.Long.Triples.Words

open Rank

variable {a b m n L K : Nat} {w : Code} {r : Tag}

/-- Each entry records a true start and the word (length, binary digits).
The start is a witness, not a claim about the first occurrence. -/
def examples : List (Nat × Code) :=
  [(32,(3,0b111)),
   (158,(5,0b11001)),
   (162,(7,0b1000101)),
   (3854,(9,0b100010001)),
   (1548,(10,0b1000001001)),
   (33,(10,0b1100000001)),
   (2553,(12,0b100000000101)),
   (11290,(13,0b1000000000011)),
   (252,(13,0b1000001000001)),
   (16833,(13,0b1100000000001)),
   (207,(13,0b1100000000011)),
   (612,(15,0b100000100000001)),
   (24204,(17,0b10001000000000101))]

def dictionary : List Code := examples.map Prod.snd

theorem size : dictionary.length = 13 ∧ dictionary.Nodup := by decide +kernel

private theorem seen : examples.all (fun t =>
    decide (t.1+t.2.1 ≤ IMark.Blocks.width) && observed t.1 t.2) = true := by
  decide +kernel

theorem witnessed (hw : w ∈ dictionary) : ∃ a, Spells a w := by
  obtain ⟨⟨a,v⟩,ht,he⟩ := List.mem_map.mp hw
  change v = w at he
  subst v
  have h := List.all_eq_true.mp seen (a,w) ht
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨a,(observed_iff h.1).mp h.2⟩

/-! ## Exhausting the possible shapes -/

/-- The first and last bits are one. Only three offsets strictly between
them can carry an additional one in the designated residue class. -/
private def slots (n x : Nat) (p q t : Bool) (i : Nat) : Bool :=
  if i = 0 ∨ i = n then true else
  i%5 == x && (if i < 5 then p else if i < 10 then q else t)

private def permitted (n x : Nat) : Prop :=
  (x = 1 ∧ (n%5 = 2 ∨ n%5 = 4)) ∨ (x = 4 ∧ (n%5 = 1 ∨ n%5 = 3))

private instance (n x : Nat) : Decidable (permitted n x) := by
  unfold permitted
  infer_instance

private def listed (n x : Nat) (p q t : Bool) : Bool :=
  (dictionary ++ absent).any fun w =>
    w.1 == n+1 && (List.range (n+1)).all fun i => digit w i == slots n x p q t i

set_option maxHeartbeats 3000000 in
private theorem exhaustive :
    ∀ (n : Fin 17) (x : Fin 5) (p q t : Bool), permitted n.val x.val →
      ((List.range n.val).any fun i => 0 < i && slots n.val x.val p q t i) = true →
      listed n.val x.val p q t = true := by
  decide +kernel

private theorem slots_eq {x : Nat} (h : Narrow 0 a n x) (hp : permitted n x)
    (hl : n ≤ 16) (i : Nat) (hi : i ≤ n) :
    block 2 3 0 (a+i) = slots n x
      (block 2 3 0 (a+x)) (block 2 3 0 (a+x+5)) (block 2 3 0 (a+x+10)) i := by
  rw [slots]
  split
  · rename_i he
    rcases he with rfl | rfl
    · simpa using h.1
    · exact h.2.1
  · rename_i he
    by_cases hr : i%5 = x
    · rw [beq_iff_eq.mpr hr, Bool.true_and]
      unfold permitted at hp
      split
      · rw [show i = x by omega]
      split
      · rw [show a+i = a+x+5 by omega]
      · rw [show a+i = a+x+10 by omega]
    · have hf : block 2 3 0 (a+i) = false := by
        apply Bool.eq_false_iff.mpr
        exact fun ht => hr (h.2.2 _ (by omega) (by omega) ht)
      simp [hr,hf]

/-- Every extracted three-letter reset on the actual zero layer is in
the dictionary. The absent candidates are eliminated by a game proof. -/
theorem from_shape (h : Shape 0 a n r) :
    ∃ w ∈ dictionary, w.1 = n+1 ∧ Spells a w := by
  obtain ⟨hg,hr,⟨i,hi,hil,hib⟩,_⟩ := h
  have hl := narrow_bound (by decide : 0 < 2) hg hr
  let x := diff (tag a) r
  have hp : permitted n x := by
    simp only [permitted, x, resets, diff, tag] at hr ⊢
    omega
  have hx : x < 5 := by unfold permitted at hp; omega
  let p := block 2 3 0 (a+x)
  let q := block 2 3 0 (a+x+5)
  let t := block 2 3 0 (a+x+10)
  have active : ((List.range n).any fun i => 0 < i && slots n x p q t i) = true := by
    apply List.any_eq_true.mpr
    exact ⟨i,List.mem_range.mpr hil,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true hi,(slots_eq hg hp hl i (by omega)).symm.trans hib⟩⟩
  have hen := exhaustive ⟨n,by omega⟩ ⟨x,hx⟩ p q t hp active
  obtain ⟨w,hw,he⟩ := List.any_eq_true.mp hen
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at he
  have hs : Spells a w := by
    intro j hj
    rw [he.2 j (by omega)]
    exact slots_eq hg hp hl j (by omega)
  rcases List.mem_append.mp hw with hd | hd
  · exact ⟨w,hd,he.1,hs⟩
  · have ha : 0 < a := by
      by_cases hz : a = 0
      · have := hg.1
        simp [hz, block, divValues, divisions] at this
      omega
    exact False.elim (excluded ha hd hs)

/-! ## Every dictionary word is minimal -/

private def scan : List Tag → Bool
  | [] => false
  | [_] => false
  | [_,_] => false
  | z::y::x::rest => decide (resets x y z) || scan (y::x::rest)

private theorem scan_iff (w : List Tag) : scan w = true ↔ Hit w := by
  induction w with
  | nil => simp [scan,Hit]
  | cons z w ih =>
    match w with
    | [] => simp [scan,Hit]
    | [_] => simp [scan,Hit]
    | _::_::_ => rw [scan, Hit, Bool.or_eq_true, decide_eq_true_iff, ih]

private def readAt (w : Code) (r i n : Nat) : List Tag :=
  letters (fun j => digit w (j-r)) (r+i) n

private theorem readAt_eq (hs : Spells a w) (hl : b+n ≤ w.1) :
    readAt w (a%5) b n = letters (block 2 3 0) (a+b) n := by
  unfold readAt
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : tag (a%5+b+n) = tag (a+b+n) := by
      apply Fin.ext
      simp only [tag]
      omega
    simp only [letters]
    rw [ih (by omega), he]
    simp only [show a%5+b+n-a%5 = b+n by omega, Nat.add_assoc a b n, hs (b+n) (by omega)]

/-- Direct five-phase tests for the whole word and for both intervals
obtained by deleting an end. The test covers all starting phases. -/
private theorem tests : dictionary.all (fun w =>
    (List.range 5).all fun r =>
      scan (readAt w r 0 w.1) &&
      !scan (readAt w r 0 (w.1-1)) &&
      !scan (readAt w r 1 (w.1-1))) = true := by
  decide +kernel

def Minimal (a n : Nat) : Prop :=
  Hit (letters (block 2 3 0) a n) ∧
  ∀ b k, a ≤ b → b+k ≤ a+n → k < n → ¬ Hit (letters (block 2 3 0) b k)

theorem minimal (hw : w ∈ dictionary) (hs : Spells a w) : Minimal a w.1 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp tests w hw) (a%5)
    (List.mem_range.mpr (by omega))
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, scan_iff] at t
  have hp : 0 < w.1 := by
    have ht := t.1.1
    by_cases he : w.1 = 0
    · rw [he] at ht
      exact False.elim ht
    omega
  rw [readAt_eq hs (by omega : 0+w.1 ≤ w.1),
    readAt_eq hs (by omega : 0+(w.1-1) ≤ w.1),
    readAt_eq hs (by omega : 1+(w.1-1) ≤ w.1), Nat.add_zero] at t
  refine ⟨t.1.1,?_⟩
  intro b k hb he hk h
  by_cases hel : b = a
  · exact t.1.2 ((scan_iff _).mpr (hit_mono h hb (by omega)))
  · exact t.2 ((scan_iff _).mpr (hit_mono h (by omega) (by omega)))

/-- The exact dictionary criterion on every finite interval. -/
theorem hit_iff (a n : Nat) :
    Hit (letters (block 2 3 0) a n) ↔
      ∃ b w, w ∈ dictionary ∧ a ≤ b ∧ b+w.1 ≤ a+n ∧ Spells b w := by
  constructor
  · intro h
    obtain ⟨b,k,r,hb,hl,ht⟩ := extract h
    obtain ⟨w,hw,he,hs⟩ := from_shape ht
    exact ⟨b,w,hw,hb,by omega,hs⟩
  · rintro ⟨b,w,hw,hb,hl,hs⟩
    exact hit_mono (minimal hw hs).1 hb hl

/-- All and only the minimal phase resets that occur in the actual
level-zero word, with no assumption about convergence. -/
theorem minimal_iff (a n : Nat) :
    Minimal a n ↔ ∃ w ∈ dictionary, w.1 = n ∧ Spells a w := by
  constructor
  · intro h
    obtain ⟨b,w,hw,hb,hl,hs⟩ := (hit_iff _ _).mp h.1
    have hn : ¬w.1 < n := fun he => h.2 b w.1 hb hl he (minimal hw hs).1
    have : b = a := by omega
    subst b
    exact ⟨w,hw,by omega,hs⟩
  · rintro ⟨w,hw,rfl,hs⟩
    exact minimal hw hs

/-! ## Uniform convergence of the full game -/

/-- Every interval of `L` heaps starting at a possible first update
contains one of the thirteen words in full. -/
def Frequent (L : Nat) : Prop :=
  ∀ a, ∃ b w, w ∈ dictionary ∧ a+3 ≤ b ∧ b+w.1 ≤ a+3+L ∧ Spells b w

theorem frequent_iff (L : Nat) : Frequent L ↔ Recurring (block 2 3 0) L :=
  forall_congr' fun a => (hit_iff (a+3) L).symm

theorem necessary (h : PaperBound 2 3 K) : Frequent K := by
  exact (frequent_iff K).mpr (recurring_of_sync (zero_of_bound (.inr ⟨rfl,rfl⟩) h))

theorem sufficient (h : Frequent L) : PaperBound 2 3 (2*L+691) := by
  have hb := bound_of_zero23 (sync_of_recurring ((frequent_iff L).mp h))
  rwa [show 2*(L+3)+685 = 2*L+691 by omega] at hb

theorem paperBound_iff_dictionary :
    (∃ c, PaperBound 2 3 c) ↔ ∃ L, Frequent L := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_, necessary h⟩
  · rintro ⟨_,h⟩
    exact ⟨_, sufficient h⟩

end IMark.Long.Triples.Words
