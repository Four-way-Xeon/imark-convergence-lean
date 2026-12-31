import IMark.Research.ResetWord
import IMark.Research.Transfer14

/-!
# Seven states for the four-heap zero memory

In the game with steps 1 and 4, any four consecutive updated zero bits
have no adjacent ones. Of the eight windows satisfying this restriction,
`1001` and `0001` have identical future behaviour and the same most recent
bit. We use seven states. The transition and the image of a set of states
are checked against the original Boolean recurrence below.
-/

namespace IMark.Long.SevenPhase

open Rank

abbrev State := Fin 7
abbrev input := block 1 4 0

theorem row : Star 1 4 := .inl ⟨rfl,rfl⟩

variable {m a b n k L x s : Nat} {B p q : Nat → Bool}

def valid (x : Nat) : Bool := [0,1,2,4,5,8,9,10].contains x

def label : Nat → State
  | 1 | 9 => 1
  | 2 => 2
  | 4 => 3
  | 5 => 4
  | 8 => 5
  | 10 => 6
  | _ => 0

def raw (t : State) := [0,1,2,4,5,8,10][t.val]?.getD 0

def next (t : State) (h : Bool) : State := label (step 1 4 h (raw t))

def state (p : Nat → Bool) (a : Nat) := label (frame 1 p a)

def bitNow (t : State) := (raw t).testBit 0

private theorem encodes : ∀ t : State, raw t < 16 ∧ valid (raw t) ∧ label (raw t) = t := by
  decide +kernel

private theorem transition : ∀ (x : Fin 16) (h : Bool), valid x.val →
    valid (step 1 4 h x.val) ∧ label (step 1 4 h x.val) = next (label x.val) h ∧
    bitNow (label x.val) = x.val.testBit 0 := by
  decide +kernel

private theorem adjacent :
    ∀ x y z w : Bool, (x = true → y = false) → (y = true → z = false) →
      (z = true → w = false) → valid (pack x y z w) = true := by
  decide +kernel

theorem valid_after (hp : Tracks 1 4 a B p) (hb : a+3 ≤ b) : valid (frame 1 p b) := by
  have ne (i : Nat) (hi : b ≤ i) (h : p i = true) : p (i+1) = false := by
    rw [hp _ (by omega), Nat.add_sub_cancel, h]
    simp
  exact adjacent (p b) (p (b+1)) (p (b+2)) (p (b+3))
    (ne _ (by omega)) (ne _ (by omega)) (ne _ (by omega))

theorem step_eq (hp : Tracks 1 4 a B p) (hb : a ≤ b) (hv : valid (frame 1 p b)) :
    valid (frame 1 p (b+1)) ∧ state p (b+1) = next (state p b) (B (b+4)) := by
  have h := transition ⟨_,frame_lt row p b⟩ (B (b+4)) hv
  unfold state
  rw [hp.slide row hb]
  exact ⟨h.1,h.2.1⟩

theorem last_eq (hv : valid (frame 1 p b)) : bitNow (state p b) = p (b+3) :=
  (transition ⟨_,frame_lt row p b⟩ false hv).2.2.trans (frame_last row p b)

def run (B : Nat → Bool) (m : Nat) (t : State) : Nat → State
  | 0 => t
  | k+1 => next (run B m t k) (B (m+k))

theorem run_eq (hp : Tracks 1 4 a B p) (hb : a ≤ b) (hv : valid (frame 1 p b)) (k : Nat) :
    valid (frame 1 p (b+k)) ∧ state p (b+k) = run B (b+4) (state p b) k := by
  induction k with
  | zero => exact ⟨hv,rfl⟩
  | succ k ih =>
    rw [← Nat.add_assoc, run, show b+4+k = b+k+4 by omega, ← ih.2]
    exact step_eq hp (by omega) ih.1

theorem realize (a : Nat) (B : Nat → Bool) (t : State) :
    ∃ p, Tracks 1 4 a B p ∧ valid (frame 1 p a) ∧ state p a = t := by
  refine ⟨fromBits 1 4 a B (raw t), fromBits_tracks row _ _ _, ?_⟩
  unfold state
  rw [fromBits_frame row (encodes t).1]
  exact (encodes t).2

/-- A reset identifies all seven states. -/
def Reset (B : Nat → Bool) (m L : Nat) : Prop :=
  ∀ s t, run B m s L = run B m t L

def Recurring (B : Nat → Bool) (L : Nat) : Prop := ∀ a, Reset B (a+4) L

theorem recurring_of_sync (h : Sync 1 4 L B) : Recurring B L := by
  intro a s t
  obtain ⟨p,hp,hv,he⟩ := realize a B s
  obtain ⟨q,hq,hw,ht⟩ := realize a B t
  have eq := (reset_iff row).mpr (show Agree 1 4 B a (a+L) from h a)
  rw [← he, ← ht, ← (run_eq hp (Nat.le_refl _) hv L).2,
    ← (run_eq hq (Nat.le_refl _) hw L).2, state, state, eq p q hp hq]

theorem sync_of_recurring (h : Recurring B L) : Sync 1 4 (L+6) B := by
  intro a p q hp hq n hn
  let b := n-(L+3)
  have hb : a+3 ≤ b := by unfold b; omega
  obtain ⟨hv,he⟩ := run_eq hp (by omega) (valid_after hp hb) L
  obtain ⟨hw,ht⟩ := run_eq hq (by omega) (valid_after hq hb) L
  rw [show n = b+L+3 by unfold b; omega, ← last_eq hv, ← last_eq hw, he, ht,
    h b (state p b) (state q b)]

theorem bound_iff_recurring :
    (∃ c, PaperBound 1 4 c) ↔ ∃ L, Recurring input L := by
  rw [bound_iff_zero14]
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,recurring_of_sync h⟩
  · rintro ⟨_,h⟩
    exact ⟨_,sync_of_recurring h⟩

/-! ## Image of a set of phases -/

/-- Bit `i` marks state `i`. This expression is just the image under
`next`, with simultaneous shifts for states moving the same distance. -/
def image (s : Nat) (h : Bool) : Nat :=
  let shared := ((s &&& 2) <<< 1) ||| ((s &&& 16) <<< 2) |||
    ((s &&& 32) >>> 5) ||| ((s &&& 64) >>> 3)
  if h then shared ||| (s &&& 1) ||| ((s &&& 4) <<< 1) ||| ((s &&& 8) <<< 2)
  else shared ||| ((s &&& 1) <<< 1) ||| ((s &&& 4) <<< 2) ||| ((s &&& 8) >>> 2)

def flat (s : Nat) := s &&& (s-1) == 0

set_option maxHeartbeats 3000000 in
private theorem mask_spec : ∀ (s : Fin 128) (h : Bool),
    image s.val h < 128 ∧ ∀ i : State,
      ((image s.val h).testBit i.val = true ↔
        ∃ y : State, s.val.testBit y.val = true ∧ next y h = i) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem flat_spec : ∀ s : Fin 128,
    flat s.val = true ↔ ∀ x y : State,
      s.val.testBit x.val = true → s.val.testBit y.val = true → x = y := by
  decide +kernel

theorem image_mem (hs : s < 128) (h : Bool) (i : State) :
    (image s h).testBit i.val = true ↔
      ∃ y : State, s.testBit y.val = true ∧ next y h = i :=
  (mask_spec ⟨_,hs⟩ h).2 i

theorem image_lt (hs : s < 128) (h : Bool) : image s h < 128 :=
  (mask_spec ⟨_,hs⟩ h).1

def sweep (B : Nat → Bool) (m s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => image (sweep B m s k) (B (m+k))

theorem sweep_add (B : Nat → Bool) (m s i j : Nat) :
    sweep B m s (i+j) = sweep B (m+i) (sweep B m s i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, sweep, ih, ← Nat.add_assoc m i j]
    rfl

theorem all_mem : ∀ t : State, (127 : Nat).testBit t.val = true := by decide +kernel

theorem sweep_lt (B : Nat → Bool) (m k : Nat) : sweep B m 127 k < 128 := by
  induction k with
  | zero => exact (by decide : 127 < 128)
  | succ k ih => exact image_lt ih _

private theorem members (B : Nat → Bool) (m k : Nat) (y : State) :
    (sweep B m 127 k).testBit y.val = true ↔ ∃ x, run B m x k = y := by
  induction k generalizing y with
  | zero => exact iff_true_intro (all_mem y) |>.trans (iff_true_intro ⟨y,rfl⟩).symm
  | succ k ih =>
    rw [sweep, image_mem (sweep_lt _ _ _)]
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨x,rfl⟩ := (ih u).mp hu
      exact ⟨x,rfl⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_, (ih _).mpr ⟨x,rfl⟩, rfl⟩

theorem reset_iff_flat :
    Reset B m k ↔ flat (sweep B m 127 k) = true := by
  rw [(flat_spec ⟨_,sweep_lt B m k⟩)]
  constructor
  · intro h i j hi hj
    obtain ⟨x,rfl⟩ := (members _ _ _ _).mp hi
    obtain ⟨y,rfl⟩ := (members _ _ _ _).mp hj
    exact h x y
  · intro h x y
    exact h _ _ ((members _ _ _ _).mpr ⟨x,rfl⟩) ((members _ _ _ _).mpr ⟨y,rfl⟩)

/-! ## Minimal phase resets and their prefixes -/

theorem run_add (B : Nat → Bool) (m i j : Nat) (t : State) :
    run B m t (i+j) = run B (m+i) (run B m t i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [← Nat.add_assoc, run, ih, ← Nat.add_assoc m i j]
    rfl

theorem Reset.extend (h : Reset B a L) (hl : m ≤ a) (hr : a+L ≤ m+n) :
    Reset B m n := by
  intro s t
  rw [show n = (a-m+L)+(m+n-(a+L)) by omega, run_add, run_add B m (a-m+L) _ t,
    run_add B m (a-m) L s, run_add B m (a-m) L t, Nat.add_sub_of_le hl,
    h _ (run B m t (a-m))]

theorem Reset.pos (h : Reset B m L) : 0 < L := by
  cases L with
  | zero => exact False.elim ((by decide : (0 : State) ≠ 1) (h 0 1))
  | succ n => omega

/-- Neither the prefix nor the suffix obtained by deleting a letter
resets all seven states. By extension this excludes every proper factor. -/
def Minimal (B : Nat → Bool) (m L : Nat) : Prop :=
  Reset B m L ∧ ¬Reset B m (L-1) ∧ ¬Reset B (m+1) (L-1)

theorem Reset.minimal (h : Reset B m L) :
    ∃ a n, m ≤ a ∧ a+n ≤ m+L ∧ Minimal B a n := by
  induction L generalizing m with
  | zero => have := h.pos; omega
  | succ L ih =>
    by_cases hl : Reset B m L
    · obtain ⟨a,n,ha,hn,he⟩ := ih hl
      exact ⟨a,n,ha,by omega,he⟩
    by_cases hr : Reset B (m+1) L
    · obtain ⟨a,n,ha,hn,he⟩ := ih hr
      exact ⟨a,n,by omega,by omega,he⟩
    exact ⟨m,L+1,by omega,by omega,h,hl,hr⟩

theorem Minimal.continues (h : Minimal B m L) (hk : k < L) :
    flat (sweep B m 127 k) = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  exact h.2.1 ((reset_iff_flat.mpr hc).extend (by omega) (by omega))

/-- If the images of the prefixes with and without the first letter
ever agree, the whole word cannot be minimal. -/
theorem Minimal.separate (h : Minimal B m L) (hk : k+1 ≤ L) :
    sweep B m 127 (k+1) ≠ sweep B (m+1) 127 k := by
  intro he
  apply h.2.2
  rw [reset_iff_flat, show L-1 = k+(L-(k+1)) by omega, sweep_add, ← he,
    show m+1+k = m+(k+1) by omega, ← sweep_add, Nat.add_sub_of_le hk]
  exact reset_iff_flat.mp h.1

/-- Length and binary digits, most significant bit first. -/
abbrev Code := Nat × Nat

def encode (B : Nat → Bool) (m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (encode B m k <<< 1) ||| (B (m+k)).toNat

def word (B : Nat → Bool) (m k : Nat) : Code := (k, encode B m k)

def digit (w : Code) (i : Nat) := w.2.testBit (w.1-1-i)

private theorem shift_zero (s : Nat) (b : Bool) :
    ((s <<< 1) ||| b.toNat).testBit 0 = b := by
  cases b <;> simp

private theorem shift_pos (s : Nat) (b : Bool) (n : Nat) :
    ((s <<< 1) ||| b.toNat).testBit (n+1) = s.testBit n := by
  have he : Nat.testBit 1 (n+1) = false := by
    rw [show 1 = 2^0 by rfl, Nat.testBit_two_pow]
    simp
  cases b <;> simp [Nat.testBit_or, Nat.testBit_shiftLeft, he]

theorem digit_eq (B : Nat → Bool) (m : Nat) (hi : k < L) :
    digit (word B m L) k = B (m+k) := by
  induction L with
  | zero => omega
  | succ L ih =>
    simp only [digit,word,encode,Nat.add_sub_cancel]
    by_cases he : k = L
    · subst k
      rw [Nat.sub_self,shift_zero]
    rw [show L-k = (L-1-k)+1 by omega, shift_pos]
    exact ih (by omega)

end IMark.Long.SevenPhase
