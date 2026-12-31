import IMark.Research.RankLayers

/-!
# A bounded shift suffices to witness any binary discrepancy

For either starred subtraction pair, fix *any* Boolean blocking word.
If some seeds disagree at a specified heap, the all-false and all-true
seeds disagree at that very heap for a nearby start.  The shift is at
most three for {1,4} and at most one for {2,3}.

We propagate a Boolean observable backwards through a sliding window.
A cut is its truth table, stored as a natural number.  A small certificate
lists the possible cuts and an upper bound on the distance to a cut that
separates the two constant windows.  Lean verifies closure and each
distance inequality, including for cuts whose observations are constant.
-/

namespace IMark.Long.Rank

variable {u v a b c n m k : Nat} {B p q : Nat → Bool}

def Star (u v : Nat) : Prop := (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)

theorem Star.pos (g : Star u v) : 0 < u ∧ u < v := by
  unfold Star at g
  omega

def shift (u : Nat) : Nat := if u = 1 then 3 else 1

/-- The last observation occupies the low bit. -/
def pack (x y z w : Bool) : Nat :=
  8 * x.toNat + 4 * y.toNat + 2 * z.toNat + w.toNat

def frame (u : Nat) (p : Nat → Bool) (a : Nat) : Nat :=
  if u = 1 then pack (p a) (p (a+1)) (p (a+2)) (p (a+3))
  else pack false (p a) (p (a+1)) (p (a+2))

def step (u v : Nat) (b : Bool) (s : Nat) : Nat :=
  (2 * s) % (2 ^ v) +
    (!(b || s.testBit (u-1) || s.testBit (v-1))).toNat

theorem frame_lt (g : Star u v) (p : Nat → Bool) (a : Nat) :
    frame u p a < 2 ^ v := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (by decide +kernel : ∀ x y z w : Bool, pack x y z w < 16) _ _ _ _
  · exact (by decide +kernel : ∀ y z w : Bool, pack false y z w < 8) _ _ _

theorem frame_last (g : Star u v) (p : Nat → Bool) (a : Nat) :
    (frame u p a).testBit 0 = p (a + (v-1)) := by
  have e : ∀ x y z w : Bool, (pack x y z w).testBit 0 = w := by decide +kernel
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact e _ _ _ _

theorem Tracks.slide (g : Star u v) (hp : Tracks u v a B p) (ha : a ≤ b) :
    frame u p (b+1) = step u v (B (b+v)) (frame u p b) := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have e : ∀ x y z w d : Bool,
        pack y z w (!(d || w || x)) = step 1 4 d (pack x y z w) := by decide +kernel
    change pack (p (b+1)) (p (b+2)) (p (b+3)) (p (b+4)) = _
    rw [hp (b+4) (by omega), show b+4-1 = b+3 by omega, Nat.add_sub_cancel]
    exact e _ _ _ _ _
  · have e : ∀ x y z d : Bool,
        pack false y z (!(d || y || x)) = step 2 3 d (pack false x y z) := by decide +kernel
    change pack false (p (b+1)) (p (b+2)) (p (b+3)) = _
    rw [hp (b+3) (by omega), show b+3-2 = b+1 by omega, Nat.add_sub_cancel]
    exact e _ _ _ _

/-- Total Boolean play from one constant seed window. -/
def play (u v a : Nat) (B : Nat → Bool) (seed : Bool) (m : Nat) : Bool :=
  if 0 < u ∧ u < v ∧ a + v ≤ m then
    !(B m || play u v a B seed (m-u) || play u v a B seed (m-v))
  else seed
termination_by m
decreasing_by all_goals omega

theorem play_tracks (g : Star u v) (a : Nat) (B : Nat → Bool) (s : Bool) :
    Tracks u v a B (play u v a B s) := by
  intro n hn
  rw [play, ite_eq_left ⟨g.pos.1, g.pos.2, hn⟩]

private theorem play_frame (g : Star u v) (a : Nat) (B : Nat → Bool) (s : Bool) :
    frame u (play u v a B s) a = if s then 2 ^ v - 1 else 0 := by
  have e (m : Nat) (h : m < a + v) : play u v a B s m = s := by
    rw [play, ite_eq_right (by omega)]
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [frame, ↓reduceIte]
    rw [e a (by omega), e (a+1) (by omega), e (a+2) (by omega), e (a+3) (by omega)]
    cases s <;> rfl
  · unfold frame
    rw [ite_eq_right (by decide : ¬ 2 = 1)]
    rw [e a (by omega), e (a+1) (by omega), e (a+2) (by omega)]
    cases s <;> rfl

private abbrev Cut := Nat × Nat

private def cuts14 : List Cut :=
  [ (43690, 0), (85, 0), (0, 0), (3850, 1), (3855, 0),
    (12337, 0), (12336, 2), (13107, 0), (17732, 2), (17733, 0),
    (17476, 3), (21845, 0), (47786, 0), (47802, 0), (48042, 0),
    (48059, 3), (65450, 0), (65535, 0), (16469, 0), (16448, 3),
    (17493, 0), (20565, 0), (20560, 2), (61685, 1), (61680, 0),
    (36746, 0), (36751, 1), (34952, 0), (44970, 0), (44975, 2),
    (53130, 0), (53199, 2), (52360, 0), (52428, 0), (53198, 0),
    (12405, 0), (13175, 0), (45233, 1), (45232, 0), (41120, 0),
    (47803, 2), (20302, 1), (20303, 0), (24415, 0), (68, 1),
    (17749, 0), (65467, 1), (2570, 2), (49066, 0), (49087, 3),
    (62965, 2), (17, 0), (28789, 0), (28784, 1), (30583, 0),
    (65518, 0), (1280, 1), (1285, 0), (64255, 1), (64250, 0),
    (12320, 2), (13090, 1), (53215, 2), (52445, 1), (16452, 3),
    (49083, 3), (35466, 0), (30069, 0) ]

private def cuts23 : List Cut :=
  [ (170, 0), (3, 0), (0, 0), (17, 0), (84, 1),
    (85, 0), (236, 0), (238, 0), (252, 0), (255, 0),
    (171, 1), (19, 0) ]

private def table (u : Nat) := if u = 1 then cuts14 else cuts23

private def flat (v : Nat) (s : Cut) : Bool :=
  (List.range (2^v)).all fun i => s.1.testBit i == s.1.testBit 0

private def separates (v : Nat) (s : Cut) : Bool :=
  s.1.testBit 0 != s.1.testBit (2^v - 1)

/-- A left extension is the pullback of a cut through one update.
If it distinguishes some states but not the extreme states, its allotted
distance is strictly larger than that of the previous cut. -/
private def edge (u v : Nat) (b : Bool) (r s : Cut) : Bool :=
  (flat v s || separates v s || decide (r.2 < s.2)) &&
  (List.range (2^v)).all fun i => s.1.testBit i == r.1.testBit (step u v b i)

private def base (v : Nat) : Cut := ((2^(2^v)-1) * 2 / 3, 0)

private def verify (u v : Nat) : Bool :=
  (table u).contains (base v) &&
  (List.range (2^v)).all (fun i => (base v).1.testBit i == i.testBit 0) &&
  (table u).all fun r =>
    decide (r.2 ≤ shift u) &&
    (table u).any (edge u v false r) &&
    (table u).any (edge u v true r)

set_option maxHeartbeats 3000000 in
private theorem verified (g : Star u v) : verify u v = true := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel

private theorem extension (g : Star u v) (d : Bool)
    {r : Cut} (hr : r ∈ table u) :
    r.2 ≤ shift u ∧ ∃ s ∈ table u, edge u v d r s = true := by
  have h := verified g
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨hs, hf⟩, ht⟩ := h.2 r hr
  exact ⟨hs, by cases d; exact hf; exact ht⟩

private def Seen (u v a m : Nat) (B : Nat → Bool) (r : Cut) : Prop :=
  ∀ p, Tracks u v a B p → r.1.testBit (frame u p a) = p m

private def Located (u v a m : Nat) (B : Nat → Bool) (r : Cut) : Prop :=
  ∀ p q, Tracks u v a B p → Tracks u v a B q → p m ≠ q m →
    ∃ b, a ≤ b ∧ b ≤ a + r.2 ∧ play u v b B false m ≠ play u v b B true m

private theorem located_now (g : Star u v) {r : Cut}
    (hr : Seen u v a m B r) (hs : separates v r = true) : Located u v a m B r := by
  intro p q hp hq hne
  refine ⟨a, Nat.le_refl _, Nat.le_add_right _ _, ?_⟩
  rw [← hr _ (play_tracks g a B false), ← hr _ (play_tracks g a B true),
    play_frame g, play_frame g]
  exact bne_iff_ne.mp hs

private theorem search (g : Star u v) (hm : a + (v-1) + k = m) :
    ∃ r ∈ table u, Seen u v a m B r ∧ Located u v a m B r := by
  induction k generalizing a with
  | zero =>
    have h := verified g
    simp only [verify, Bool.and_eq_true, List.all_eq_true,
      List.contains_iff_mem, beq_iff_eq] at h
    have hr : Seen u v a m B (base v) := by
      intro p hp
      rw [h.1.2 _ (List.mem_range.mpr (frame_lt g p a)), frame_last g]
      exact congrArg p (by omega)
    have hs : separates v (base v) = true := by
      rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide +kernel
    exact ⟨base v, h.1.1, hr, located_now g hr hs⟩
  | succ k ih =>
    obtain ⟨r, hr, seen, loc⟩ := ih (a := a+1) (by omega)
    obtain ⟨s, hs, e⟩ := (extension g (B (a+v)) hr).2
    simp only [edge, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq] at e
    have later (p) (hp : Tracks u v a B p) : Tracks u v (a+1) B p :=
      fun n hn => hp n (by omega)
    have now : Seen u v a m B s := by
      intro p hp
      rw [e.2 _ (List.mem_range.mpr (frame_lt g p a)), ← hp.slide g (Nat.le_refl _)]
      exact seen _ (later p hp)
    refine ⟨s, hs, now, ?_⟩
    rcases e.1 with (fl | extreme) | dist
    · simp only [flat, List.all_eq_true, beq_iff_eq] at fl
      intro p q hp hq hne
      apply False.elim <| hne _
      rw [← now _ hp, ← now _ hq, fl _ (List.mem_range.mpr (frame_lt g p a)),
        fl _ (List.mem_range.mpr (frame_lt g q a))]
    · exact located_now g now extreme
    · intro p q hp hq hne
      obtain ⟨b, h1, h2, h3⟩ := loc p q (later p hp) (later q hq) hne
      exact ⟨b, by omega, by omega, h3⟩

/-- The shifted witness is at the same target heap, even for arbitrary
blocking words that do not come from a game. -/
theorem extreme_witness (g : Star u v) (hp : Tracks u v a B p)
    (hq : Tracks u v a B q) (hm : a + (v-1) ≤ m) (hne : p m ≠ q m) :
    ∃ b, a ≤ b ∧ b ≤ a + shift u ∧ play u v b B false m ≠ play u v b B true m := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨r, hr, _, loc⟩ := search (B := B) g hk.symm
  obtain ⟨b, h1, h2, h3⟩ := loc p q hp hq hne
  have := (extension g false hr).1
  exact ⟨b, h1, by omega, h3⟩

/-- Four fixed pairs of trajectories suffice for each start. -/
def Tests (u v c : Nat) : Prop :=
  ∀ j, j < 4 → ∀ a m, a + c ≤ m →
    play u v a (block u v j) false m = play u v a (block u v j) true m

theorem tests_of_bound (g : Star u v) (h : PaperBound u v c) :
    Tests u v (2 * v + c) := by
  intro j _ a m hm
  exact to_layer g.pos.1 g.pos.2 h j a _ _ (play_tracks g _ _ _) (play_tracks g _ _ _) m hm

theorem bound_of_tests (g : Star u v) (hc : v ≤ c) (h : Tests u v c) :
    PaperBound u v (4 * (c + shift u)) := by
  apply of_layers g.pos.1 g.pos.2 (by omega)
  intro j hj a p q hp hq n hn
  apply Classical.byContradiction
  intro hne
  obtain ⟨b, _, hb, ne⟩ := extreme_witness g hp hq (by omega) hne
  exact ne (h j hj b n (by omega))

/-- An exact criterion for the *existence* of a full uniform bound. -/
theorem bound_iff_tests (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ c, Tests u v c := by
  constructor
  · rintro ⟨c, h⟩
    exact ⟨_, tests_of_bound g h⟩
  · rintro ⟨c, h⟩
    have h' : Tests u v (v + c) := fun j hj a m hm => h j hj a m (by omega)
    exact ⟨_, bound_of_tests g (by omega) h'⟩

end IMark.Long.Rank
