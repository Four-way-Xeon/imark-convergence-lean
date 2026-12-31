import IMark.Research.LocalReset

/-!
# Projecting a paper bound to zero bits without any delay

From a start at least as large as the smaller subtraction, an arbitrary
Boolean history lifts to a legal sequence by assigning 0 or 1 to each
seed position. Earlier starts require special care because a legal
seed may be forced to be zero. In the two starred games a short prefix
certifies that these exceptional starts synchronize before a later
pair of legal histories still differs.
-/

namespace IMark.Long.Rank

variable {u v a b c k m n : Nat} {p q : Nat → Bool}

namespace Start

private def lift (u v a : Nat) (p : Nat → Bool) (m : Nat) : Nat :=
  if 0 < u ∧ u < v ∧ a+v ≤ m then
    mex (lift u v a p (m-v) :: lift u v a p (m-u) :: divValues u v m)
  else if p m then 0 else 1
termination_by m
decreasing_by all_goals omega

private theorem lift_legal (hu : 0 < u) (hv : u < v) (ha : u ≤ a) :
    Legal u v a (lift u v a p) := by
  constructor
  · intro m hm
    rw [lift, ite_eq_left ⟨hu,hv,hm⟩]
  · intro m hm h
    rw [lift, ite_eq_right (by omega)]
    have he : 1 ≤ (moves u v m).length := by
      unfold moves
      split
      · simp
      · simp [IMark.moves, hu, show u ≤ m by omega]
    split <;> omega

private theorem lift_bit (hu : 0 < u) (hv : u < v) (ha : u ≤ a)
    (hp : Tracks u v a (block u v 0) p) (m : Nat) :
    bit 0 (lift u v a p) m = p m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : a+v ≤ m
    · have ht := zero_tracks (lift_legal (p := p) hu hv ha).1
      rw [ht m hm, hp m hm, ih (m-u) (by omega), ih (m-v) (by omega)]
    unfold bit
    rw [lift, ite_eq_right (by omega)]
    cases p m <;> rfl

/-- Every Boolean seed is represented by a legal mex seed at positive
starts at least as large as the smaller subtraction. -/
theorem positive (hu : 0 < u) (hv : u < v) (h : PaperBound u v c) (ha : u ≤ a) :
    Agree u v (block u v 0) a (a+c) := by
  intro p q hp hq n hn
  have he := h.tail hu hv (lift_legal (p := p) hu hv ha)
    (lift_legal (p := q) hu hv ha) hn
  rw [← lift_bit hu hv ha hp n, ← lift_bit hu hv ha hq n, bit, bit, he]

-- These short prefixes cover the ordinary startup checks. For the first
-- star we include two more reset positions used in the delay theorem.
private def length (u : Nat) := if u = 1 then 172 else 48

private theorem enough (u : Nat) : 48 ≤ length u := by
  unfold length
  split <;> decide
private def first (u i : Nat) : Bool :=
  (if u = 1 then 0x2529290a5284a4294a1429094a5294250a4a149429285290a490a5294a4a10a5 else 108958054549603 : Nat).testBit i

private def division (u i : Nat) : Bool :=
  (i%2 == 0 && first u (i/2)) || (i%3 == 0 && first u (i/3))

private def prefixOK (u v : Nat) : Prop :=
  ∀ i : Fin (length u), v ≤ i.val → first u i.val =
    !(division u i.val || first u (i.val-u) || first u (i.val-v))

private theorem verified (g : Star u v) : prefixOK u v := by
  unfold prefixOK
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem at_start (g : Star u v) (hm : m < v) :
    bit 0 (value u v) m = first u m := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  all_goals rcases this with rfl|rfl|rfl|rfl <;> first | omega | decide +kernel

private theorem block_eq (hm : 0 < m) :
    block u v 0 m = ((m%2 == 0 && bit 0 (value u v) (m/2)) ||
      (m%3 == 0 && bit 0 (value u v) (m/3))) := by
  apply Bool.eq_iff_iff.mpr
  rw [block, decide_eq_true_eq]
  simp only [bit, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    divValues, List.mem_map, mem_divisions, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h|⟨q,⟨s,hs,_,_,hd,rfl⟩,he⟩)
    · omega
    rcases hs with rfl|rfl <;> omega
  · rintro (⟨h,he⟩|⟨h,he⟩)
    · exact Or.inr ⟨_,⟨2,Or.inl rfl,by omega,hm,by omega,rfl⟩,he⟩
    · exact Or.inr ⟨_,⟨3,Or.inr rfl,by omega,hm,by omega,rfl⟩,he⟩

private theorem prefix_true (g : Star u v) (hm : m < length u) :
    bit 0 (value u v) m = first u m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m < v
    · exact at_start g h
    have hg := g.pos
    have ht := zero_tracks (real_follows (u := u) (v := v) hg.1 hg.2 0)
    rw [ht m (by omega), block_eq (by omega), ih (m/2) (by omega) (by omega),
      ih (m/3) (by omega) (by omega), ih (m-u) (by omega) (by omega),
      ih (m-v) (by omega) (by omega)]
    exact (verified g ⟨m,hm⟩ (by simp; omega)).symm

private def replay (u v a s : Nat) : Nat → Nat
  | 0 => s
  | k+1 => step u v (division u (a+k+v)) (replay u v a s k)

private theorem replay_eq (g : Star u v) (hp : Tracks u v a (block u v 0) p)
    (hk : a+k+v ≤ 2*length u) : frame u p (a+k) = replay u v a (frame u p a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hg := g.pos
    rw [Nat.add_succ, hp.slide g (by omega), ih (by omega), replay,
      block_eq (by omega), prefix_true g (by omega), prefix_true g (by omega)]
    rfl

private theorem first_window (g : Star u v) (s : Bool) :
    frame u (play u v a (block u v 0) s) a = if s then 2^v-1 else 0 := by
  have he (i : Nat) (hi : i < a+v) : play u v a (block u v 0) s i = s := by
    rw [play, ite_eq_right (by omega)]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [frame, ↓reduceIte, he a (by omega), he (a+1) (by omega),
      he (a+2) (by omega), he (a+3) (by omega)]
    cases s <;> rfl
  · simp only [frame, ite_eq_right (by decide : ¬(2:Nat) = 1), he a (by omega),
      he (a+1) (by omega), he (a+2) (by omega)]
    cases s <;> rfl

-- Use starts 51 and 49. The last bits differ at offset 37 in each case.
private theorem lower (g : Star u v)
    (h : ∀ a, u ≤ a → Agree u v (block u v 0) a (a+c)) : 38 ≤ c := by
  let a := if u = 1 then 51 else 49
  let k := 38-v
  have ha : u ≤ a ∧ a+k+v ≤ 2*length u ∧ k+(v-1) = 37 := by
    unfold a k
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  by_cases hc : c ≤ 37
  · have ht (s : Bool) : Tracks u v a (block u v 0) (play u v a (block u v 0) s) :=
      play_tracks g _ _ _
    have he := h a ha.1 _ _ (ht false) (ht true) (a+k+(v-1)) (by omega)
    have hl (s : Bool) :
        (replay u v a (if s then 2^v-1 else 0) k).testBit 0 =
          play u v a (block u v 0) s (a+k+(v-1)) := by
      rw [← first_window (a := a) g s, ← replay_eq g (ht s) ha.2.1]
      exact frame_last g _ _
    have ne : (replay u v a 0 k).testBit 0 ≠ (replay u v a (2^v-1) k).testBit 0 := by
      unfold a k
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
    exact False.elim (ne ((hl false).trans (he.trans (hl true).symm)))
  · omega

-- A four-bit or three-bit seed with no legality checks.
private theorem early (g : Star u v) (ha : a < u) :
    Agree u v (block u v 0) a (a+38) := by
  intro p q hp hq
  have hw : ∀ s : Fin 16, replay u v a s.val 38 = replay u v a 0 38 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [show a = 0 by omega]
      decide +kernel
    · have : a = 0 ∨ a = 1 := by omega
      rcases this with rfl|rfl <;> decide +kernel
  have he (r : Nat → Bool) (hr : Tracks u v a (block u v 0) r) :
      frame u r (a+38) = replay u v a 0 38 := by
    have hl : 2^v ≤ 16 ∧ a+38+v ≤ 2*length u := by
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> constructor
      all_goals first | decide | have := enough 1; have := enough 2; omega
    rw [replay_eq g hr hl.2]
    exact hw ⟨_, Nat.lt_of_lt_of_le (frame_lt g r a) hl.1⟩
  exact same_of_frame (b := a+38) g hp hq (by omega) (by omega)
    ((he p hp).trans (he q hq).symm)

private theorem reset14 (a k : Nat) (hk : a+k+4 ≤ 344)
    (hr : ∀ s : Fin 16, replay 1 4 a s.val k = replay 1 4 a 0 k) :
    Agree 1 4 (block 1 4 0) a (a+k) := by
  have g : Star 1 4 := Or.inl ⟨rfl,rfl⟩
  intro p q hp hq
  have he (r : Nat → Bool) (ht : Tracks 1 4 a (block 1 4 0) r) :
      frame 1 r (a+k) = replay 1 4 a 0 k := by
    rw [replay_eq g ht hk]
    exact hr ⟨_, frame_lt g r a⟩
  exact same_of_frame (b := a+k) g hp hq (by omega) (by omega)
    ((he p hp).trans (he q hq).symm)

/-- Two short resets cover the starts below 320. -/
theorem small14 (ha : a < 320) : Agree 1 4 (block 1 4 0) a (a+276) := by
  by_cases h : a ≤ 269
  · exact (reset14 269 7 (by decide) (by decide +kernel)).extend h (by omega)
  · exact (reset14 320 19 (by decide) (by decide +kernel)).extend (by omega) (by omega)

end Start

theorem zero_sync_lower (g : Star u v) (h : Sync u v c (block u v 0)) : 38 ≤ c :=
  Start.lower g (fun a _ => h a)

/-- No delay is lost in the necessary zero test, even at start zero. -/
theorem zero_of_bound (g : Star u v) (h : PaperBound u v c) :
    Sync u v c (block u v 0) := by
  have pos (a) (ha : u ≤ a) := Start.positive g.pos.1 g.pos.2 h ha
  have hc := Start.lower g pos
  intro a
  by_cases ha : u ≤ a
  · exact pos a ha
  · exact (Start.early g (by omega : a < u)).extend (by omega) (by omega)

end IMark.Long.Rank
