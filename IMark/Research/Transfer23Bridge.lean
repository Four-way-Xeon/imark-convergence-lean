import IMark.Research.Transfer23Model
import IMark.Research.ResetWord

/-!
# Embedding the true game in the finite 2,3 diagram

Coordinates of every row are measured in units of the original heap.
The identity at a position divisible by d follows by taking its quotient
before applying the recurrence. In particular the deepest rows do not
assume divisibility of the base by any number larger than 36.
-/

namespace IMark.Long.Rank.Transfer.Local23.Bridge

variable {a i d e j k s n m : Nat} {p q : Nat → Bool}

theorem star23 : Star 2 3 := Or.inr ⟨rfl,rfl⟩

abbrev G := value 2 3
abbrev gate := block 2 3

private theorem mex_hit (xs : List Nat) :
    mex xs = j ↔ ¬mex xs < j ∧ j ∉ xs := by
  constructor
  · intro h
    exact ⟨by omega, by rw [← h]; exact mex_not_mem xs⟩
  · rintro ⟨h, hj⟩
    have : ¬ j < mex xs := fun h' => hj (mem_of_lt_mex h')
    omega

theorem real_tracks (j a : Nat) : Tracks 2 3 a (gate j) (bit j G) := by
  intro m hm
  have h := real_follows (u := 2) (v := 3) (by decide) (by decide) a m hm
  apply Bool.eq_iff_iff.mpr
  simp only [gate, block, bit, G, h, decide_eq_true_eq, mex_hit, List.mem_cons,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  grind

private def offer (e j n : Nat) := decide (e ∣ n) && bit j G (n/e)

private theorem gate_eq (hn : 0 < n) (hj : j < 2) :
    gate j n = ((j == 1 && bit 0 G n) || (offer 2 j n || offer 3 j n)) := by
  apply Bool.eq_iff_iff.mpr
  rw [gate, block, decide_eq_true_eq]
  simp only [bit, G, offer, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    divValues, List.mem_map, mem_divisions, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h|⟨q,⟨s,hs,_,_,hdiv,rfl⟩,he⟩)
    · exact Or.inl (by omega)
    rcases hs with rfl|rfl <;> omega
  · rintro (h|⟨h,he⟩|⟨h,he⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨_,⟨2,Or.inl rfl,by omega,hn,h,rfl⟩,he⟩
    · exact Or.inr ⟨_,⟨3,Or.inr rfl,by omega,hn,h,rfl⟩,he⟩

def diagram (s : Nat) (p : Nat → Bool) : Model where
  start := s
  val d j i := bit j G ((36*s+i)/d - 3)
  one i := p (36*s+i-3)
  zero k i := fromBits 2 3 (36*s+267) (gate 0) (seed k) (36*s+267+i)

private theorem read_add (hd : 0 < d) :
    (diagram s p).read d j (i+k*d) =
      (decide (d ∣ 36*s+i) && bit j G ((36*s+i)/d+k-3)) := by
  simp only [Model.read, Model.active, diagram, ← Nat.add_assoc,
    Nat.add_mul_div_right _ _ hd, ← Nat.dvd_add_iff_left (Nat.dvd_mul_left d k)]

private theorem signal (hd : 0 < d) (he : 0 < e) (h : d ∣ 36*s+i) :
    (diagram s p).read (e*d) j (i+3*(e*d)) = offer e j ((36*s+i)/d) := by
  have q : e*d ∣ 36*s+i ↔ e ∣ (36*s+i)/d := by
    rw [← Nat.mul_dvd_mul_iff_right (a := e) (b := (36*s+i)/d) hd, Nat.div_mul_cancel h]
  rw [read_add (Nat.mul_pos he hd), Nat.add_sub_cancel, offer, Nat.div_div_eq_div_mul,
    Nat.mul_comm d e]
  simp only [q]

private theorem both (hd : 0 < d) (h : d ∣ 36*s+i) :
    (diagram s p).blocked d j i =
      (offer 2 j ((36*s+i)/d) || offer 3 j ((36*s+i)/d)) := by
  rw [Model.blocked, show 6*d = 3*(2*d) by omega, show 9*d = 3*(3*d) by omega,
    signal hd (by decide) h, signal hd (by decide) h]

private theorem actual (hs : 288 ≤ 36*s) (hd : 0 < d) (hu : d ≤ 81) (hj : j < 2) :
    (diagram s p).read d j (i+3*d) = ((diagram s p).active d i &&
      !((j == 1 && (diagram s p).read d 0 (i+3*d)) || (diagram s p).read d j (i+d) ||
        (diagram s p).read d j i || (diagram s p).blocked d j i)) := by
  have hn : 3 ≤ (36*s+i)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h₁ : (diagram s p).read d j (i+d) =
      (decide (d ∣ 36*s+i) && bit j G ((36*s+i)/d-2)) := by
    simpa only [Nat.one_mul, show (36*s+i)/d+1-3 = (36*s+i)/d-2 by omega] using
      (read_add (i := i) (k := 1) (s := s) (p := p) (j := j) hd)
  have h₀ : (diagram s p).read d j i =
      (decide (d ∣ 36*s+i) && bit j G ((36*s+i)/d-3)) := rfl
  rw [read_add hd, read_add hd, h₁, h₀]
  change _ = (decide (d ∣ 36*s+i) && _)
  by_cases h : d ∣ 36*s+i
  · rw [both hd h]
    simp only [h, decide_true, Bool.true_and, Nat.add_sub_cancel]
    rw [real_tracks j 0 _ (by omega), gate_eq (by omega) hj]
    simp only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]
  · simp [h]

private theorem read_root :
    (diagram s p).read 1 j (i+3) = bit j G (36*s+i) := by
  simpa only [Nat.mul_one, Nat.div_one, Nat.one_dvd, decide_true, Bool.true_and,
    Nat.add_sub_cancel] using
      (read_add (i := i) (k := 3) (s := s) (p := p) (j := j) (by decide : 0 < 1))

private theorem root_eq (hi : 0 < 36*s+i) (hj : j < 2) :
    gate j (36*s+i) =
      ((j == 1 && bit 0 G (36*s+i)) || (diagram s p).blocked 1 j i) := by
  rw [gate_eq hi hj, both (by decide) (Nat.one_dvd _), Nat.div_one]

private theorem other (ha : a+3 ≤ 36*s) (hp : Tracks 2 3 a (gate 1) p) :
    (diagram s p).one (i+3) = !((diagram s p).read 1 0 (i+3) ||
      (diagram s p).one (i+1) || (diagram s p).one i || (diagram s p).blocked 1 1 i) := by
  rw [read_root]
  change p (36*s+(i+3)-3) = !(_ || p (36*s+(i+1)-3) || p (36*s+i-3) || _)
  rw [show 36*s+(i+3)-3 = 36*s+i by omega, show 36*s+(i+1)-3 = 36*s+i-2 by omega,
    hp (36*s+i) (by omega), root_eq (p := p) (by omega) (by decide)]
  simp only [beq_self_eq_true, Bool.true_and, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

private theorem different :
    (diagram s p).different i = true ↔ p (36*s+i) ≠ bit 1 G (36*s+i) := by
  rw [Model.different, read_root, bne_iff_ne]
  change p (36*s+(i+3)-3) ≠ _ ↔ _
  rw [show 36*s+(i+3)-3 = 36*s+i by omega]

private theorem disagree (ha : a+3 ≤ 36*s) (hp : Tracks 2 3 a (gate 1) p)
    (hn : 36*s+602 ≤ n) (hd : p n ≠ bit 1 G n) (hi : 2 ≤ i) (hi' : i < 603) :
    ((diagram s p).different i || (diagram s p).different (i-1) ||
      (diagram s p).different (i-2)) = true := by
  simp only [Bool.or_eq_true, different]
  by_cases h : p (36*s+i) = bit 1 G (36*s+i)
  · by_cases h' : p (36*s+(i-1)) = bit 1 G (36*s+(i-1))
    · exact Or.inr fun h'' => by
        have e : frame 2 p (36*s+i-2) = frame 2 (bit 1 G) (36*s+i-2) := by
          rw [frame, frame, ite_eq_right (by decide : ¬2 = 1),
            ite_eq_right (by decide : ¬2 = 1),
            show 36*s+i-2+2 = 36*s+i by omega, show 36*s+i-2+1 = 36*s+(i-1) by omega,
            show 36*s+i-2 = 36*s+(i-2) by omega, h, h', h'']
        exact hd (same_of_frame star23 hp (real_tracks 1 a) (by omega)
          (Nat.le_refl _) e n (by omega))
    · exact Or.inl (Or.inr h')
  · exact Or.inl (Or.inl h)

private theorem initial (hi : i < 3) :
    (diagram s p).zero k i = (seed k).testBit (2-i) := by
  change fromBits _ _ _ _ _ _ = _
  rw [fromBits, ite_eq_right (by omega),
    show 36*s+267+3-1-(36*s+267+i) = 2-i by omega]

private theorem update (hi : 3 ≤ i) :
    (diagram s p).zero k i = !((diagram s p).zero k (i-2) ||
      (diagram s p).zero k (i-3) || (diagram s p).blocked 1 0 (267+i)) := by
  change fromBits 2 3 (36*s+267) (gate 0) (seed k) (36*s+267+i) =
    !(fromBits 2 3 (36*s+267) (gate 0) (seed k) (36*s+267+(i-2)) ||
      fromBits 2 3 (36*s+267) (gate 0) (seed k) (36*s+267+(i-3)) || _)
  rw [fromBits_tracks star23 _ _ _ _ (by omega),
    show 36*s+267+i-2 = 36*s+267+(i-2) by omega,
    show 36*s+267+i-3 = 36*s+267+(i-3) by omega,
    show 36*s+267+i = 36*s+(267+i) by omega,
    root_eq (p := p) (by omega) (by decide)]
  simp only [show (0 == 1) = false by decide, Bool.false_and, Bool.false_or,
    Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

/-- An assumed zero reset and a surviving level-one discrepancy would
realize every clause of the local finite diagram. -/
theorem laws_of_reset (hs : 288 ≤ 36*s) (ha : a+3 ≤ 36*s)
    (hp : Tracks 2 3 a (gate 1) p) (hn : 36*s+602 ≤ n) (hd : p n ≠ bit 1 G n)
    (hreset : Agree 2 3 (gate 0) (36*s+267) (36*s+330)) :
    (diagram s p).Laws where
  actual := fun _ hd hu _ hj _ _ => actual hs hd hu hj
  other := fun _ _ => other ha hp
  different_in := fun _ hi hi' => disagree ha hp hn hd hi hi'
  initial := fun _ _ _ hi => initial hi
  update := fun _ _ _ hi _ => update hi
  merged := by
    intro k _ i hi _
    rw [show 270+i = 267+i+3 by omega, read_root, ← Nat.add_assoc]
    exact hreset _ _ (fromBits_tracks star23 _ _ _) (real_tracks 0 _) _ (by omega)

-- A short prefix handles the starting heaps which are too small to use
-- the finite diagram at the first multiple of 36. Three bits per cell.
private def prefixValue (m : Nat) : Nat :=
  (0x328325005304a40148029005204a40128029005200a60148129005204a40148129005204a0194012c22404480890912022404484880d220224264a00940129005204a4012c224069004a0c94012c224064a00a40128025004a4014812c02d204a00940129025004a0192802900520c94014812c048901a401691203240488089011203283240489091202240 >>> (3*m)) % 8

private theorem prefix_eq {m : Nat} (hm : m < 375) : G m = prefixValue m := by
  have checked : (List.range 375).all (fun i => prefixValue i ==
      mex ((moves 2 3 i).map prefixValue)) = true := by decide +kernel
  induction m using Nat.strongRecOn with
  | ind i ih =>
    have h := beq_iff_eq.mp (List.all_eq_true.mp checked i (List.mem_range.mpr hm))
    unfold G
    rw [value_eq, h]
    apply congrArg mex
    apply List.map_congr_left
    intro j hj
    have hji := smaller hj
    exact ih j hji (by omega)

private def prefixGate (n : Nat) :=
  (prefixValue n == 0) || ((divisions [2,3] n).map prefixValue).contains 1

private theorem stopped (hm : 372 ≤ m) (ht : m ≤ 374) : gate 1 m = true := by
  have h : prefixGate m = true := by
    have : m = 372 ∨ m = 373 ∨ m = 374 := by omega
    rcases this with rfl|rfl|rfl <;> decide +kernel
  have e : ((divisions [2,3] m).map G) = ((divisions [2,3] m).map prefixValue) := by
    apply List.map_congr_left
    intro j hj
    have hmem : j ∈ moves 2 3 m := by
      simp only [moves, IMark.moves]
      split <;> split <;> simp [hj]
    have := smaller hmem
    exact prefix_eq (by omega)
  change decide (G m < 1 ∨ 1 ∈ (divisions [2,3] m).map G) = true
  rw [e, prefix_eq (by omega)]
  simp only [prefixGate, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rw [decide_eq_true_eq]
  exact h.imp_left fun h' => by omega

private theorem short_start (ha : a ≤ 285)
    (hp : Tracks 2 3 a (gate 1) p) (hq : Tracks 2 3 a (gate 1) q)
    (hn : 372 ≤ n) : p n = q n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rw [hp m (by omega), hq m (by omega)]
    by_cases ht : m ≤ 374
    · simp [stopped hn ht]
    rw [ih (m-2) (by omega) (by omega), ih (m-3) (by omega) (by omega)]

variable (reject : ∀ x : Model, ¬ x.Laws)
include reject

theorem local_split (hs : 288 ≤ 36*s) (ha : a+3 ≤ 36*s)
    (hp : Tracks 2 3 a (gate 1) p) (hn : 36*s+602 ≤ n) (hd : p n ≠ bit 1 G n) :
    ¬Agree 2 3 (gate 0) (36*s+267) (36*s+330) :=
  fun e => reject _ (laws_of_reset hs ha hp hn hd e)

/-- Every multiple of 36 supplies 63 updates with no zero reset.
The next interval overlaps the previous one in exactly 27 updates. -/
theorem extend_split (hs : 288 ≤ 36*s) (ha : a+3 ≤ 36*s)
    (hp : Tracks 2 3 a (gate 1) p) (hn : 36*(s+k)+602 ≤ n)
    (hd : p n ≠ bit 1 G n) : ¬Agree 2 3 (gate 0) (36*s+267) (36*(s+k)+330) := by
  induction k with
  | zero => exact local_split reject hs ha hp hn hd
  | succ k ih =>
    exact splice twoTracks23 (by omega) (by omega) (by omega) (ih (by omega))
      (local_split reject (s := s+(k+1)) (by omega) (by omega) hp hn hd)

set_option maxRecDepth 2400 in
/-- The additive transfer depends only on local exclusion of the diagram. -/
theorem transfer {c : Nat} (hc : 28 ≤ c) (h : Sync 2 3 c (gate 0)) :
    Sync 2 3 (c+612) (gate 1) := by
  intro a p q hp hq n hn
  by_cases small : a ≤ 285
  · exact short_start small hp hq (by omega)
  let s := (a+38)/36
  let k := (c-28)/36
  have eq {t : Nat → Bool} (ht : Tracks 2 3 a (gate 1) t) : t n = bit 1 G n := by
    apply Classical.byContradiction
    intro ne
    have sep := extend_split reject (s := s) (k := k) (by omega) (by omega) ht
      (by omega) ne
    exact sep (fun z w hz hw m hm => h _ _ _ hz hw m (by omega))
  exact (eq hp).trans (eq hq).symm

end IMark.Long.Rank.Transfer.Local23.Bridge
