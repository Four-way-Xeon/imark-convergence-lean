import IMark.Research.ResetWord

/-!
# Rank at most two for the second Boolean layer

The level-one blocker consists of true zeros together with division moves
to positions of value one. Apart from the positions of true zeros, we
permit arbitrary blockers on multiples of two or three. The true zeros
are themselves constrained by a binary recurrence. For the first game
one further local obstruction suffices.
-/

namespace IMark.Long.Rank.LevelOne

variable {u v a b k m n r x c : Nat} {p q t : Nat → Bool}
  {xs : List Nat} {h : List Bool}

private def active (u v x : Nat) : Bool :=
  !(x.testBit (u-1) || x.testBit (v-1))

private def possible (r : Nat) : Bool := r%2 == 0 || r%3 == 0

private def banned (u r : Nat) (h : List Bool) : Bool :=
  u == 1 && r%6 == 3 && h[2]?.getD false && h[4]?.getD false

private def choices (b : Bool) : List Bool := if b then [false,true] else [false]
private def front (u v : Nat) (b : Bool) (xs : List Nat) :=
  (xs.map (step u v b)).eraseDups

-- Every bit pushed into h certifies a real division move to zero.
-- A false bit need not mean the absence of such a move.
private def check (u v : Nat) : Nat → Nat → Nat → List Nat → List Bool → Bool
  | 0, _, _, xs, _ => decide (xs.length ≤ 2)
  | k+1, r, x, xs, h =>
    decide (xs.length ≤ 2) ||
    (choices (possible r && active u v x && !banned u r h)).all fun s =>
    let y := step u v s x
    (choices (possible r && !y.testBit 0)).all fun t =>
      check u v k (r+1) y (front u v (y.testBit 0 || t) xs) (s::h)

private def root (u v k r : Nat) :=
  let xs := List.range (2^v)
  xs.all fun x => check u v k r x xs []

private def History (u v n : Nat) (h : List Bool) : Prop :=
  ∀ i, h[i]?.getD false = true → i < n ∧ block u v 0 (n-1-i) = true

private theorem history_add {s : Bool} (hh : History u v n h)
    (he : s = true → block u v 0 n = true) : History u v (n+1) (s::h) := by
  intro i hi
  cases i with
  | zero => exact ⟨by omega, he hi⟩
  | succ i =>
    obtain ⟨lt, hb⟩ := hh i hi
    rw [show n+1-1-(i+1) = n-1-i by omega]
    exact ⟨by omega, hb⟩

private theorem div_hit {j : Nat} (h : j ∈ divValues u v n) :
    (n%2 = 0 ∧ value u v (n/2) = j) ∨ (n%3 = 0 ∧ value u v (n/3) = j) := by
  obtain ⟨q, hq, he⟩ := List.mem_map.mp h
  obtain ⟨d, hd, _, _, hm, rfl⟩ := mem_divisions.mp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact Or.inl ⟨by omega, he⟩
  · exact Or.inr ⟨by omega, he⟩

private theorem zero_hit (h : block u v 0 n = true) :
    (n%2 = 0 ∧ value u v (n/2) = 0) ∨ (n%3 = 0 ∧ value u v (n/3) = 0) := by
  rw [block, decide_eq_true_eq] at h
  exact div_hit (h.resolve_left (by omega))

private theorem adj {i j : Nat} (e : i+1 = j) (hi : value 1 4 i = 0)
    (hj : value 1 4 j = 0) : False := by
  subst j
  rw [value_eq] at hj
  apply mex_not_mem ((moves 1 4 (i+1)).map (value 1 4))
  rw [hj]
  apply List.mem_map.mpr
  refine ⟨i, ?_, hi⟩
  simp only [moves, IMark.moves, Nat.add_sub_cancel]
  split <;> simp

-- If 6 divides n-3, the blockers at n and n-5 must come from division
-- by three and two respectively. Either source of a blocker at n-3
-- would then be adjacent to a true zero.
private theorem not_banned (g : Star u v) (hr : n%6 = r%6)
    (hh : History u v n h) (ha : block u v 0 n = true) :
    banned u r h = false := by
  cases e : banned u r h
  · rfl
  apply False.elim
  simp only [banned, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨hu, hm⟩, hp⟩, hq⟩ := e
  have hv : v = 4 := by unfold Star at g; omega
  subst u v
  obtain ⟨_, hp'⟩ := hh _ hp
  obtain ⟨_, hq'⟩ := hh _ hq
  rcases zero_hit ha with hz|hz
  · omega
  rcases zero_hit hq' with he|he
  · rcases zero_hit hp' with hs|hs
    · exact adj (by omega) he.2 hs.2
    · exact adj (by omega) hs.2 hz.2
  · omega

private theorem pick {s t : Bool} (h : t = true → s = true) : t ∈ choices s := by
  cases s <;> cases t <;> simp_all [choices]

private def real (u v : Nat) := bit 0 (value u v)

private theorem actual {r : Nat} (g : Star u v) (hn : v ≤ n)
    (hr : n%6 = r%6) (hh : History u v n h)
    (hx : x = frame u (real u v) (n-v)) :
    ∃ s ∈ choices (possible r && active u v x && !banned u r h),
      History u v (n+1) (s::h) ∧
      step u v s x = frame u (real u v) (n+1-v) ∧
      ∃ t ∈ choices (possible r && !(step u v s x).testBit 0),
        ((step u v s x).testBit 0 || t) = block u v 1 n := by
  have hreal : Tracks u v 0 (block u v 0) (real u v) :=
    zero_tracks (real_follows g.pos.1 g.pos.2 0)
  let s := block u v 0 n && active u v x
  have hs : s = true → block u v 0 n = true := fun e => (Bool.and_eq_true_iff.mp e).1
  have hstep : step u v s x = frame u (real u v) (n+1-v) := by
    rw [show n+1-v = n-v+1 by omega, hreal.slide g (Nat.zero_le _),
      Nat.sub_add_cancel hn, ← hx]
    simp only [step, s, active]
    cases block u v 0 n <;> cases x.testBit (u-1) <;>
      cases x.testBit (v-1) <;> rfl
  refine ⟨s, pick ?_, history_add hh hs, hstep, ?_⟩
  · intro e
    have ht := not_banned g hr hh (hs e)
    simp only [possible, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      ht, Bool.not_false, and_true]
    exact ⟨by have := zero_hit (hs e); omega, (Bool.and_eq_true_iff.mp e).2⟩
  · rw [hstep, frame_last g, show n+1-v+(v-1) = n by have := g.pos; omega]
    by_cases he : value u v n = 0
    · exact ⟨false, pick (by simp), by simp [real, bit, block, he]⟩
    refine ⟨decide (1 ∈ divValues u v n), pick ?_, ?_⟩
    · intro e
      have := div_hit (of_decide_eq_true e)
      simp only [possible, real, bit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨by omega, he⟩
    · simp [real, bit, block, he, show ¬value u v n < 1 by omega]


private theorem short {i j l : Nat} (hi : i ∈ xs) (hj : j ∈ xs)
    (hl : l ∈ xs) (hx : xs.length ≤ 2) :
    i = j ∨ i = l ∨ j = l := by
  match xs with
  | [] => simp at hi
  | [_] => simp_all
  | [_,_] => simp_all; grind
  | _::_::_::_ => simp at hx

private theorem next (g : Star u v) (hp : Tracks u v a (block u v 1) p)
    (hn : a+v ≤ n) (hx : frame u p (n-v) ∈ xs) :
    frame u p (n+1-v) ∈ front u v (block u v 1 n) xs := by
  rw [show n+1-v = n-v+1 by omega, hp.slide g (by omega), Nat.sub_add_cancel (by omega)]
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,hx,rfl⟩)

private theorem sound (g : Star u v) (hp : Tracks u v a (block u v 1) p)
    (hq : Tracks u v a (block u v 1) q) (ht : Tracks u v a (block u v 1) t)
    (hn : a+v ≤ n) (hr : n%6 = r%6) (hc : n+k ≤ c+v)
    (hh : History u v n h) (hx : x = frame u (real u v) (n-v))
    (ip : frame u p (n-v) ∈ xs) (iq : frame u q (n-v) ∈ xs) (it : frame u t (n-v) ∈ xs)
    (ok : check u v k r x xs h = true) : Merge p q t c := by
  induction k generalizing n r x xs h
  all_goals
    have small (hs : xs.length ≤ 2) : Merge p q t c := by
      rcases short ip iq it hs with e|e|e
      · exact Or.inl (same_of_frame g hp hq (by omega) (by omega) e)
      · exact Or.inr (Or.inl (same_of_frame g hp ht (by omega) (by omega) e))
      · exact Or.inr (Or.inr (same_of_frame g hq ht (by omega) (by omega) e))
    simp only [check, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  · exact small ok
  · rename_i k ih
    rcases ok with hs | hs
    · exact small hs
    obtain ⟨s, hs', hh', hx', z, hz, eq⟩ := actual g (by omega) hr hh hx
    have hit := hs s hs' z hz
    rw [eq] at hit
    exact ih (n := n+1) (r := r+1) (by omega) (by omega) (by omega) hh' hx'
      (next g hp hn ip) (next g hq hn iq) (next g ht hn it) hit

private theorem from_root (g : Star u v) (hr : root u v k r = true) :
    TwoTracks u v (block u v 1) (k+5) := by
  intro a p q t hp hq ht
  let n := a+v+5 - (a+v+5 + 6 - r%6)%6
  have hm : a+v ≤ n := by omega
  have he : n%6 = r%6 := by omega
  have mem (s : Nat → Bool) : frame u s (n-v) ∈ List.range (2^v) :=
    List.mem_range.mpr (frame_lt g _ _)
  exact sound g hp hq ht hm he (k := k) (by omega) (h := []) (by intro i hi; simp at hi)
    rfl (mem _) (mem _) (mem _) (List.all_eq_true.mp hr _ (mem _))

set_option maxHeartbeats 8000000 in
private theorem checked14 : root 1 4 30 1 = true := by decide +kernel
private theorem checked23 : root 2 3 10 3 = true := by decide +kernel

theorem rank14 : TwoTracks 1 4 (block 1 4 1) 35 :=
  from_root (Or.inl ⟨rfl,rfl⟩) checked14

theorem rank23 : TwoTracks 2 3 (block 2 3 1) 15 :=
  from_root (Or.inr ⟨rfl,rfl⟩) checked23

end IMark.Long.Rank.LevelOne
