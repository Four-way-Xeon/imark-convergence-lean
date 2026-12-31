import IMark.Research.TwoLayers

/-!
# Four three-letter tests for the game with subtraction steps 2 and 3

Read the heap numbers of the blocked positions in a binary layer,
reduce them modulo five, and compress each run of equal residues to
one letter. Take forward differences modulo five. A phase reset occurs
exactly when two consecutive differences are

    (1,1), (1,3), (4,2), or (4,4).

The proof works for arbitrary blocking sequences. Each of the eight
binary seed windows represents one of five phases. Unblocked steps
preserve the phase. Two different consecutive blocking residues reduce
the five phases to two. A new letter either merges these two phases
or leaves exactly the two determined by the last two distinct letters.

For the actual game the high-layer estimate of `HighBounds` leaves only
the two low layers to test. Whether these patterns occur with bounded
gaps in both real layers remains a separate question.
-/

namespace IMark.Long.Triples

open Rank

abbrev Tag := Fin 5

/-- Difference in the chronological direction, as a number from 0 to 4. -/
def diff (x y : Tag) := (y.val + 5 - x.val) % 5

/-- The three letters are supplied in chronological order. -/
def resets (x y z : Tag) : Prop :=
  (diff x y = 1 ∧ (diff y z = 1 ∨ diff y z = 3)) ∨
  (diff x y = 4 ∧ (diff y z = 2 ∨ diff y z = 4))

instance (x y z : Tag) : Decidable (resets x y z) := by
  unfold resets
  infer_instance

/-- A blocked heap of residue `r` pushes phases `r` and `r-1` apart.
All arithmetic on tags is modulo five. -/
def push (r a : Tag) : Tag :=
  if a = r then a + 1 else if a + 1 = r then a + 4 else a

/-- Residue words are stored newest first for efficient extension. -/
def run : List Tag → Tag → Tag
  | [], a => a
  | r :: w, a => push r (run w a)

def Flat (w : List Tag) : Prop := ∀ a b, run w a = run w b

/-- Look for a consecutive triple in a compressed word. -/
def Hit : List Tag → Prop
  | [] => False
  | [_] => False
  | [_,_] => False
  | z :: y :: x :: w => resets x y z ∨ Hit (y :: x :: w)

def Reduced : List Tag → Prop
  | [] => True
  | r :: w => w.head? ≠ some r ∧ Reduced w

private theorem idempotent : ∀ r a : Tag, push r (push r a) = push r a := by
  decide +kernel

/-- The complete finite transition check. For a pair of phases which
survive the first two letters, the third merges them exactly in the
four listed cases. -/
private theorem third :
    ∀ x y z a b : Tag, x ≠ y → y ≠ z →
      push y (push x a) ≠ push y (push x b) →
      (push z (push y (push x a)) = push z (push y (push x b)) ↔ resets x y z) := by
  decide +kernel

/-- A pair of distinct letters has exactly two possible output phases.
The quantified `a` and `b` exhibit both, and `t` tests every input. -/
theorem two_letters : ∀ x y : Tag, x ≠ y → ∃ a b : Tag,
    a ≠ b ∧ (∃ s, push y (push x s) = a) ∧ (∃ s, push y (push x s) = b) ∧
    ∀ t, push y (push x t) = a ∨ push y (push x t) = b := by
  decide +kernel

private theorem flat_three {x y z : Tag} {w : List Tag} (hxy : x ≠ y) (hyz : y ≠ z) :
    Flat (z :: y :: x :: w) ↔ resets x y z ∨ Flat (y :: x :: w) := by
  constructor
  · intro h
    by_cases ok : resets x y z
    · exact .inl ok
    right
    intro a b
    apply Classical.byContradiction
    intro ne
    exact ok ((third x y z (run w a) (run w b) hxy hyz ne).mp (h a b))
  · rintro (ok | h) a b
    · by_cases he : run (y :: x :: w) a = run (y :: x :: w) b
      · exact congrArg (push z) he
      exact (third x y z (run w a) (run w b) hxy hyz he).mpr ok
    · exact congrArg (push z) (h a b)

/-- Exact word criterion with no restriction on length. -/
theorem flat_iff_hit {w : List Tag} (hr : Reduced w) : Flat w ↔ Hit w := by
  induction w with
  | nil =>
    rw [Hit]
    exact iff_false_intro (fun h => (by decide : (0 : Tag) ≠ 1) (h 0 1))
  | cons z w ih =>
    rw [Reduced] at hr
    cases w with
    | nil =>
      rw [Hit]
      exact iff_false_intro ((by decide +kernel : ∀ z : Tag, ¬∀ a b, push z a = push z b) z)
    | cons y w =>
      have hyz : y ≠ z := by simpa using hr.1
      cases w with
      | nil =>
        obtain ⟨a,b,ne,⟨i,hi⟩,⟨j,hj⟩,_⟩ := two_letters y z hyz
        rw [Hit]
        exact iff_false_intro (fun h => ne (hi.symm.trans ((h i j).trans hj)))
      | cons x w =>
        have hxy : x ≠ y := by simpa [Reduced] using (show Reduced (y::x::w) from hr.2) |>.1
        rw [flat_three hxy hyz, ih hr.2, Hit]

/-! ## Collecting the blocked residues -/

def tag (n : Nat) : Tag := ⟨n%5, by omega⟩

def add (r : Tag) (w : List Tag) : List Tag :=
  if w.head? = some r then w else r :: w

/-- Compressed residues on the half-open interval `[m,m+L)`, newest first. -/
def letters (B : Nat → Bool) (m : Nat) : Nat → List Tag
  | 0 => []
  | k+1 =>
    let w := letters B m k
    if B (m+k) then add (tag (m+k)) w else w

variable {B p q : Nat → Bool} {m n a c k L : Nat}

theorem letters_reduced (B : Nat → Bool) (m L : Nat) : Reduced (letters B m L) := by
  induction L with
  | zero => exact True.intro
  | succ k ih =>
    simp only [letters]
    split
    · rw [add]
      split
      · exact ih
      · exact ⟨by assumption, ih⟩
    · exact ih

theorem run_add (r : Tag) (w : List Tag) (a : Tag) :
    run (add r w) a = push r (run w a) := by
  rw [add]
  split
  · rename_i h
    cases w with
    | nil => simp at h
    | cons x w =>
      have : x = r := by simpa using h
      subst x
      exact (idempotent r (run w a)).symm
  · rfl

/-! ## The exact five-phase quotient of the eight binary windows -/

/-- The two next unblocked zero slots in the periodic continuation
would have residues `a` and `a+1`, with `a = phase r x y z`.
Here `r` is the next heap residue and `x,y,z` are the preceding zero
bits in chronological order. -/
def phase (r : Tag) (x y z : Bool) : Tag :=
  r + (if x then (if z then 3 else if y then 2 else 1)
       else if y then (if z then 3 else 2) else if z then 4 else 0)

def current (p : Nat → Bool) (m : Nat) : Tag :=
  phase (tag m) (p (m-3)) (p (m-2)) (p (m-1))

def output (r s : Tag) (b : Bool) : Bool :=
  !b && (s == r || s+1 == r)

private theorem next :
    ∀ (r : Tag) (x y z b : Bool),
      (!(b || y || x)) = output r (phase r x y z) b ∧
      phase (r+1) y z (!(b || y || x)) =
        if b then push r (phase r x y z) else phase r x y z := by
  decide +kernel

private theorem onto :
    ∀ r s : Tag, ∃ x y z : Bool, phase r x y z = s := by
  decide +kernel

private theorem tag_succ (n : Nat) : tag (n+1) = tag n + 1 := by
  apply Fin.ext
  change (n+1)%5 = (n%5+1)%5
  rw [Nat.mod_add_mod]

theorem current_step (hp : Tracks 2 3 a B p) (hm : a+3 ≤ m) :
    p m = output (tag m) (current p m) (B m) ∧
    current p (m+1) =
      if B m then push (tag m) (current p m) else current p m := by
  simp only [current, tag_succ, show m+1-3 = m-2 by omega, show m+1-2 = m-1 by omega,
    Nat.add_sub_cancel]
  rw [hp m hm]
  exact next _ _ _ _ _

theorem current_run (hp : Tracks 2 3 a B p) (hm : a+3 ≤ m) (L : Nat) :
    current p (m+L) = run (letters B m L) (current p m) := by
  induction L with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, (current_step hp (by omega : a+3 ≤ m+k)).2, ih]
    simp only [letters]
    cases B (m+k) <;> simp [run_add]

private def seeded (B : Nat → Bool) (a : Nat) (x y z : Bool) (m : Nat) : Bool :=
  if a+3 ≤ m then !(B m || seeded B a x y z (m-2) || seeded B a x y z (m-3))
  else if m=a then x else if m=a+1 then y else z
termination_by m
decreasing_by all_goals omega

/-- Every phase is realizable at the first update, with no assumptions
on the supplied blocking word. -/
theorem realize (B : Nat → Bool) (a : Nat) (s : Tag) :
    ∃ p, Tracks 2 3 a B p ∧ current p (a+3) = s := by
  obtain ⟨x,y,z,h⟩ := onto (tag (a+3)) s
  refine ⟨seeded B a x y z, ?_, ?_⟩
  · intro n hn
    rw [seeded, ite_eq_left hn]
  · have hx : seeded B a x y z a = x := by
      rw [seeded, ite_eq_right (by omega), ite_eq_left rfl]
    have hy : seeded B a x y z (a+1) = y := by rw [seeded]; simp
    have hz : seeded B a x y z (a+2) = z := by rw [seeded]; simp
    rw [current, Nat.add_sub_cancel, show a+3-2 = a+1 by omega, show a+3-1 = a+2 by omega,
      hx, hy, hz, h]

/-- Exact local criterion. All binary seeds reach a common phase on
this word if and only if the word contains one of the four triples. -/
theorem hit_iff_common (B : Nat → Bool) (a L : Nat) :
    Hit (letters B (a+3) L) ↔
    ∀ p q, Tracks 2 3 a B p → Tracks 2 3 a B q →
      current p (a+3+L) = current q (a+3+L) := by
  rw [← flat_iff_hit (letters_reduced _ _ _)]
  constructor
  · intro h p q hp hq
    rw [current_run hp (Nat.le_refl _) L, current_run hq (Nat.le_refl _) L]
    exact h _ _
  · intro h x y
    obtain ⟨p, hp, he⟩ := realize B a x
    obtain ⟨q, hq, he'⟩ := realize B a y
    have hh := h p q hp hq
    rwa [current_run hp (Nat.le_refl _) L, current_run hq (Nat.le_refl _) L,
      he, he'] at hh

/-- Every `L`-heap interval starting at a possible first update contains
a resetting triple. The length is measured in heaps, before compression. -/
def Recurring (B : Nat → Bool) (L : Nat) : Prop :=
  ∀ a, Hit (letters B (a+3) L)

theorem recurring_of_sync (h : Sync 2 3 c B) : Recurring B c := by
  intro a
  apply (hit_iff_common B a c).mpr
  intro p q hp hq
  unfold current
  rw [h a p q hp hq (a+3+c-3) (by omega), h a p q hp hq (a+3+c-2) (by omega),
    h a p q hp hq (a+3+c-1) (by omega)]

theorem sync_of_recurring (h : Recurring B L) : Sync 2 3 (L+3) B := by
  intro a p q hp hq m hm
  let b := m-(L+3)
  have he : b+3+L = m := by unfold b; omega
  have hp' : Tracks 2 3 b B p := fun n hn => hp n (by omega)
  have hq' : Tracks 2 3 b B q := fun n hn => hq n (by omega)
  have eq := (hit_iff_common B b L).mp (h b) p q hp' hq'
  rw [he] at eq
  rw [(current_step hp (by omega : a+3 ≤ m)).1,
    (current_step hq (by omega : a+3 ≤ m)).1, eq]

/-- This binary criterion is independent of the origin of the word. -/
theorem sync_iff_recurring (B : Nat → Bool) :
    (∃ c, Sync 2 3 c B) ↔ ∃ L, Recurring B L := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨_, recurring_of_sync h⟩
  · rintro ⟨_, h⟩
    exact ⟨_, sync_of_recurring h⟩

/-! ## The full game -/

/-- At level zero a block is a true zero division follower. At level one
a block is a true zero heap or a true value-one division follower. -/
def Both (L : Nat) : Prop :=
  ∀ j, j < 2 → Recurring (block 2 3 j) L

theorem necessary (h : PaperBound 2 3 c) : Both (6+c) := by
  intro j _
  exact recurring_of_sync (to_layer (by decide) (by decide) h j)

/-- The two layers can use different interval lengths. Each reset
costs at most three more heaps, and the high layers cost at most 73. -/
theorem sufficient_pair {L₀ L₁ : Nat}
    (h₀ : Recurring (block 2 3 0) L₀) (h₁ : Recurring (block 2 3 1) L₁) :
    PaperBound 2 3 (L₀+L₁+79) := by
  rw [show L₀+L₁+79 = L₀+3+(L₁+3)+High.delay 2 by unfold High.delay; simp; omega]
  exact bound_of_low (.inr ⟨rfl,rfl⟩) (by omega)
    (sync_of_recurring h₀) (sync_of_recurring h₁)

theorem sufficient (h : Both L) : PaperBound 2 3 (2*L+79) := by
  rw [Nat.two_mul]
  exact sufficient_pair (h 0 (by decide)) (h 1 (by decide))

/-- Uniform convergence of the complete Grundy guesses is equivalent
to recurrence with bounded gaps of the four short patterns in both
real low layers. There is no quantification over guesses on the right. -/
theorem paperBound_iff :
    (∃ c, PaperBound 2 3 c) ↔ ∃ L, Both L := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨_, necessary h⟩
  · rintro ⟨_, h⟩
    exact ⟨_, sufficient h⟩

end IMark.Long.Triples
