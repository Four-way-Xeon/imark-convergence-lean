import IMark.Research.RankLocal

/-!
# At most two possible zero tails after a bounded number of updates

Track the set of possible zero windows, together with two sets of windows
for the real half- and third-size games. An upstream window can be forced
to output false by its own divisions only at multiples of two or three.
We allow that choice independently at every such position, subject to
the three short constraints from RankLocal. This is an overapproximation.

Each step splits the upstream states by their new output bit. The branch
is done once the main set contains at most two windows. A handful of
positions modulo 36 suffice, because a longer input containing a successful
subword is also successful. No assumption about periodic game values is
used. The finite reductions are all checked by the Lean kernel.
-/

namespace IMark.Long.Rank

variable {u v a b d n m r k c : Nat} {p q t B : Nat → Bool} {xs ys zs : List Nat}

/-- Image of a set of windows under one Boolean update. -/
private def front (u v : Nat) (b : Bool) (xs : List Nat) :=
  (xs.map (step u v b)).eraseDups

/-- Each possible upstream output, paired with the updated windows that
could have produced it. On a nonmultiple, the upstream window is held. -/
private def parent (u v d r : Nat) (xs : List Nat) : List (Bool × List Nat) :=
  if r % d ≠ 0 then [(false, xs)] else
  let fs := front u v false xs
  let fs := if r % (2*d) = 0 ∨ r % (3*d) = 0 then
    (front u v true xs ++ fs).eraseDups else fs
  [(false, fs.filter fun i => !i.testBit 0), (true, fs.filter fun i => i.testBit 0)]

private def check (u v : Nat) :
    Nat → Nat → List Nat → List Nat → List Nat → List Bool → List Bool → Bool
  | 0, _, xs, ys, zs, _, _ =>
    ys.isEmpty || zs.isEmpty || decide (xs.length ≤ 2)
  | k+1, n, xs, ys, zs, w, t =>
    ys.isEmpty || zs.isEmpty || decide (xs.length ≤ 2) ||
    (parent u v 2 n ys).all fun y =>
    (parent u v 3 n zs).all fun z =>
      Local.reject u v n y.1 z.1 w t ||
      check u v k (n+1) (front u v (y.1 || z.1) xs) y.2 z.2
        (Local.record 2 n y.1 w) (Local.record 3 n z.1 t)

private def root (u v k n : Nat) : Bool :=
  let xs := List.range (2^v)
  check u v k n xs xs xs [] []

private theorem front_mem {i : Nat} (h : i ∈ xs) (e : Bool) :
    step u v e i ∈ front u v e xs :=
  List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, h, rfl⟩)

private theorem split_parent {x : Nat} {e o : Bool}
    (hr : r % d = 0) (hx : x ∈ xs)
    (he : e = true → r % (2*d) = 0 ∨ r % (3*d) = 0)
    (ho : (step u v e x).testBit 0 = o) :
    ∃ z ∈ parent u v d r xs, z.1 = o ∧ step u v e x ∈ z.2 := by
  rw [parent, ite_eq_right (show ¬ r % d ≠ 0 from fun h => h hr)]
  have h : step u v e x ∈
      (if r % (2*d) = 0 ∨ r % (3*d) = 0 then
        (front u v true xs ++ front u v false xs).eraseDups else front u v false xs) := by
    split
    · apply List.mem_eraseDups.mpr
      apply List.mem_append.mpr
      cases e
      · exact Or.inr (front_mem hx _)
      · exact Or.inl (front_mem hx _)
    · rename_i hn
      cases e
      · exact front_mem hx _
      · exact False.elim (hn (he rfl))
  cases o
  · exact ⟨_, List.mem_cons_self, rfl, List.mem_filter.mpr ⟨h, by simp [ho]⟩⟩
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, List.mem_filter.mpr ⟨h, ho⟩⟩

theorem zero_tracks {f : Nat → Nat} (hf : Follows u v a f) :
    Tracks u v a (block u v 0) (bit 0 f) := by
  intro n hn
  apply Bool.eq_iff_iff.mpr
  simp only [bit, block, hf n hn, decide_eq_true_eq, mex_eq_zero_iff,
    List.mem_cons, Bool.not_eq_true', Bool.or_eq_false_iff]
  grind

private def upstream (u v d m : Nat) : Nat :=
  frame u (bit 0 (value u v)) ((m+d-1) / d - v)

private def offered (u v d m : Nat) : Bool :=
  decide (m % d = 0) && bit 0 (value u v) (m/d)

private theorem zero_block (hm : 0 < m) :
    block u v 0 m = (offered u v 2 m || offered u v 3 m) := by
  apply Bool.eq_iff_iff.mpr
  rw [block, decide_eq_true_eq]
  simp only [offered, bit, divValues, List.mem_map, mem_divisions,
    List.mem_cons, List.not_mem_nil, or_false, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (lt | ⟨q, ⟨d, hd, _, _, hdv, hq⟩, hv⟩)
    · omega
    subst q
    rcases hd with rfl | rfl <;> omega
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inr ⟨_, ⟨2, Or.inl rfl, by omega, hm, by omega, rfl⟩, h'⟩
    · exact Or.inr ⟨_, ⟨3, Or.inr rfl, by omega, hm, by omega, rfl⟩, h'⟩

private theorem upstream_step (g : Star u v) (hd : d = 2 ∨ d = 3)
    (hm : 3 * v ≤ m + 2) (hr : r % 36 = m % 36)
    (hx : upstream u v d m ∈ xs) :
    ∃ z ∈ parent u v d r xs, z.1 = offered u v d m ∧ upstream u v d (m+1) ∈ z.2 := by
  have hg := g.pos
  have eq : r % d = m % d := by rcases hd with rfl | rfl <;> omega
  by_cases hm' : m % d = 0
  · have hq : v ≤ m / d := by rcases hd with rfl | rfl <;> omega
    have hstep : upstream u v d (m+1) =
        step u v (block u v 0 (m/d)) (upstream u v d m) := by
      unfold upstream
      have h := (zero_tracks (real_follows (u := u) (v := v) hg.1 hg.2 0)).slide g
        (Nat.zero_le ((m+d-1) / d - v))
      rw [show (m+1+d-1) / d - v = (m+d-1) / d - v + 1 by
        rcases hd with rfl | rfl <;> omega, h]
      rw [show (m+d-1) / d - v + v = m/d by rcases hd with rfl | rfl <;> omega]
    rw [hstep]
    apply split_parent (eq.trans hm') hx
    · rw [zero_block (by omega)]
      simp only [offered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rcases hd with rfl | rfl <;> omega
    · rw [← hstep, upstream, frame_last g]
      rw [show (m+1+d-1) / d - v + (v-1) = m/d by
        rcases hd with rfl | rfl <;> omega]
      simp [offered, hm']
  · have neq : r % d ≠ 0 := by omega
    rw [parent, ite_eq_left neq]
    refine ⟨_, List.mem_cons_self, by simp [offered, hm'], ?_⟩
    have h : upstream u v d (m+1) = upstream u v d m := by
      unfold upstream
      rw [show (m+1+d-1) / d = (m+d-1) / d by rcases hd with rfl | rfl <;> omega]
    rw [h]
    exact hx

private theorem frame_first (g : Star u v) (p : Nat → Bool) (a : Nat) :
    (frame u p a).testBit (v-1) = p a := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (by decide +kernel : ∀ x y z w : Bool, (pack x y z w).testBit 3 = x) _ _ _ _
  · exact (by decide +kernel : ∀ y z w : Bool, (pack false y z w).testBit 2 = y) _ _ _

def Same (p q : Nat → Bool) (c : Nat) := ∀ n, c ≤ n → p n = q n

theorem same_of_frame (g : Star u v) (hp : Tracks u v a B p)
    (hq : Tracks u v a B q) (hb : a ≤ b) (hc : b ≤ c)
    (he : frame u p b = frame u q b) : Same p q c := by
  have h (n : Nat) (hn : b ≤ n) : frame u p n = frame u q n := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction l with
    | zero => exact he
    | succ n ih =>
      rw [Nat.add_succ, hp.slide g (by omega), hq.slide g (by omega), ih (by omega)]
  intro n hn
  rw [← frame_first g p n, ← frame_first g q n, h n (by omega)]

def Merge (p q t : Nat → Bool) (c : Nat) :=
  Same p q c ∨ Same p t c ∨ Same q t c

private theorem short {i j l : Nat} (hi : i ∈ xs) (hj : j ∈ xs)
    (hl : l ∈ xs) (hx : xs.length ≤ 2) :
    i = j ∨ i = l ∨ j = l := by
  match xs with
  | [] => simp at hi
  | [_] => simp_all
  | [_,_] => simp_all; grind
  | _::_::_::_ => simp at hx

private theorem main_step (g : Star u v) (hp : Tracks u v a B p) (hm : a + v ≤ m)
    (hx : frame u p (m-v) ∈ xs) :
    frame u p (m+1-v) ∈ front u v (B m) xs := by
  rw [show m+1-v = m-v+1 by omega, hp.slide g (by omega), Nat.sub_add_cancel (by omega)]
  exact front_mem hx _

private theorem sound {w l : List Bool} (g : Star u v)
    (hp : Tracks u v a (block u v 0) p)
    (hq : Tracks u v a (block u v 0) q)
    (ht : Tracks u v a (block u v 0) t)
    (hm : a + v ≤ m) (hd : 3 * v ≤ m + 2) (hr : r % 36 = m % 36)
    (hc : m + k ≤ c + v)
    (hx : frame u p (m-v) ∈ xs) (hx' : frame u q (m-v) ∈ xs)
    (hx'' : frame u t (m-v) ∈ xs)
    (hy : upstream u v 2 m ∈ ys) (hz : upstream u v 3 m ∈ zs)
    (hw : Local.History u v m w l)
    (h : check u v k r xs ys zs w l = true) : Merge p q t c := by
  induction k generalizing m r xs ys zs w l
  all_goals
    have hys : ys.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; simp at hy)
    have hzs : zs.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by rintro rfl; simp at hz)
    have done (hs : xs.length ≤ 2) : Merge p q t c := by
      rcases short hx hx' hx'' hs with e | e | e
      · exact Or.inl (same_of_frame g hp hq (by omega) (by omega) e)
      · exact Or.inr (Or.inl (same_of_frame g hp ht (by omega) (by omega) e))
      · exact Or.inr (Or.inr (same_of_frame g hq ht (by omega) (by omega) e))
    simp only [check, hys, hzs, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
      List.all_eq_true] at h
  · exact done h
  ·
    rename_i k ih
    rcases h with hs | hs
    · exact done hs
    obtain ⟨y, hy', hyb, hym⟩ := upstream_step g (Or.inl rfl) hd hr hy
    obtain ⟨z, hz', hzb, hzm⟩ := upstream_step g (Or.inr rfl) hd hr hz
    have hs' := hs y hy' z hz'
    have hg := g.pos
    rw [hyb, hzb] at hs'
    have ok : Local.reject u v r (offered u v 2 m) (offered u v 3 m) w l = false :=
      Local.allowed hr hw
    have checked := hs'.resolve_left (by simp [ok])
    rw [← zero_block (by omega)] at checked
    exact ih (m := m+1) (r := r+1) (by omega) (by omega) (by omega) (by omega)
      (main_step g hp hm hx) (main_step g hq hm hx') (main_step g ht hm hx'') hym hzm
      (Local.update hr hw) checked

private def Checked (u v k m : Nat) : Prop :=
  ∃ ys zs, upstream u v 2 m ∈ ys ∧ upstream u v 3 m ∈ zs ∧
    check u v k (m%36) (List.range (2^v)) ys zs [] [] = true

private theorem checked_root (g : Star u v) (he : m%36 = r)
    (hr : root u v k r = true) : Checked u v k m := by
  refine ⟨List.range (2^v), List.range (2^v),
    List.mem_range.mpr (frame_lt g _ _), List.mem_range.mpr (frame_lt g _ _), ?_⟩
  rw [he]
  exact hr

private def Covered (u v c : Nat) : Prop :=
  ∀ a, ∃ m k, a + v ≤ m ∧ 3 * v ≤ m + 2 ∧
    m + k ≤ a + c + v ∧ Checked u v k m

set_option maxHeartbeats 6000000 in
private theorem check14a : root 1 4 27 1 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem check14b : root 1 4 31 6 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem check14c : root 1 4 24 16 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem check14d : root 1 4 34 18 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem check14e : root 1 4 29 25 = true := by decide +kernel
set_option maxHeartbeats 6000000 in
private theorem check14f : root 1 4 33 28 = true := by decide +kernel

private theorem early : Checked 1 4 29 10 := by
  refine ⟨[upstream 1 4 2 10], [upstream 1 4 3 10],
    List.mem_cons_self, List.mem_cons_self, ?_⟩
  decide +kernel

private theorem check23a : root 2 3 15 8 = true := by decide +kernel
private theorem check23b : root 2 3 15 20 = true := by decide +kernel
private theorem check23c : root 2 3 18 30 = true := by decide +kernel
private theorem check23d : root 2 3 20 32 = true := by decide +kernel

private theorem covered14 : Covered 1 4 35 := by
  intro a
  have g : Star 1 4 := Or.inl ⟨rfl, rfl⟩
  by_cases small : a ≤ 2
  · exact ⟨10, 29, by omega, by omega, by omega, early⟩
  let s := a + 4 - (a + 4) % 36
  by_cases ha : (a+4)%36 ≤ 1
  · exact ⟨s+1, 27, by omega, by omega, by omega, checked_root g (by omega) check14a⟩
  by_cases hb : (a+4)%36 ≤ 6
  · exact ⟨s+6, 31, by omega, by omega, by omega, checked_root g (by omega) check14b⟩
  by_cases hc : (a+4)%36 ≤ 16
  · exact ⟨s+16, 24, by omega, by omega, by omega, checked_root g (by omega) check14c⟩
  by_cases hd : (a+4)%36 ≤ 18
  · exact ⟨s+18, 34, by omega, by omega, by omega, checked_root g (by omega) check14d⟩
  by_cases he : (a+4)%36 ≤ 25
  · exact ⟨s+25, 29, by omega, by omega, by omega, checked_root g (by omega) check14e⟩
  by_cases hf : (a+4)%36 ≤ 28
  · exact ⟨s+28, 33, by omega, by omega, by omega, checked_root g (by omega) check14f⟩
  exact ⟨s+37, 27, by omega, by omega, by omega, checked_root g (by omega) check14a⟩

private theorem covered23 : Covered 2 3 27 := by
  intro a
  have g : Star 2 3 := Or.inr ⟨rfl, rfl⟩
  let s := a + 3 - (a + 3) % 36
  by_cases h : (a + 3) % 36 ≤ 8
  · refine ⟨s + 8, 15, by omega, by omega, by omega, ?_⟩
    exact checked_root g (by omega) check23a
  by_cases h' : (a + 3) % 36 ≤ 20
  · refine ⟨s + 20, 15, by omega, by omega, by omega, ?_⟩
    exact checked_root g (by omega) check23b
  by_cases h'' : (a + 3) % 36 ≤ 30
  · refine ⟨s + 30, 18, by omega, by omega, by omega, ?_⟩
    exact checked_root g (by omega) check23c
  by_cases h''' : (a + 3) % 36 ≤ 32
  · refine ⟨s + 32, 20, by omega, by omega, by omega, ?_⟩
    exact checked_root g (by omega) check23d
  refine ⟨s + 44, 15, by omega, by omega, by omega, ?_⟩
  exact checked_root g (by omega) check23a

/-- The two traces agree on their entire zero pattern from heap `b` onwards. -/
def ZeroTail (f g : Nat → Nat) (b : Nat) : Prop :=
  ∀ n, b ≤ n → (f n = 0 ↔ g n = 0)

/-- Among any three guesses at the same start, some fixed pair agrees
on every zero test starting at the specified offset. Initial values need
not be legal. This leaves open whether the last two tails must coalesce. -/
def TwoTails (u v c : Nat) : Prop :=
  ∀ a f g h, Follows u v a f → Follows u v a g → Follows u v a h →
    ZeroTail f g (a+c) ∨ ZeroTail f h (a+c) ∨ ZeroTail g h (a+c)

/-- Every three binary trajectories from the same start have a pair
which agrees permanently as soon as the offset reaches `c`. -/
def TwoTracks (u v : Nat) (B : Nat → Bool) (c : Nat) : Prop :=
  ∀ a p q t, Tracks u v a B p → Tracks u v a B q → Tracks u v a B t →
    Merge p q t (a+c)

private theorem two_tracks (g : Star u v) (h : Covered u v c) :
    TwoTracks u v (block u v 0) c := by
  intro a p q t hp hq ht
  obtain ⟨m, k, hm, hd, hc, ys, zs, hy, hz, chk⟩ := h a
  have mem (s : Nat → Bool) (b : Nat) : frame u s b ∈ List.range (2^v) :=
    List.mem_range.mpr (frame_lt g _ _)
  exact sound (m := m) (k := k) (c := a+c) (r := m%36) g hp hq ht hm hd (by omega) hc
    (mem _ _) (mem _ _) (mem _ _) hy hz (Local.empty _ _ _) chk

theorem twoTracks14 : TwoTracks 1 4 (block 1 4 0) 35 :=
  two_tracks (Or.inl ⟨rfl,rfl⟩) covered14

theorem twoTracks23 : TwoTracks 2 3 (block 2 3 0) 27 :=
  two_tracks (Or.inr ⟨rfl,rfl⟩) covered23

private theorem two_of_covered (g : Star u v) (h : Covered u v c) :
    TwoTails u v c := by
  intro a f₁ f₂ f₃ h₁ h₂ h₃
  have eq {f f' : Nat → Nat} (he : Same (bit 0 f) (bit 0 f') (a+c)) :
      ZeroTail f f' (a+c) := by
    intro n hn
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp (he n hn)
  have hr := two_tracks g h a _ _ _ (zero_tracks h₁) (zero_tracks h₂) (zero_tracks h₃)
  rcases hr with e | e | e
  · exact Or.inl (eq e)
  · exact Or.inr (Or.inl (eq e))
  · exact Or.inr (Or.inr (eq e))

theorem rank14 : TwoTails 1 4 35 :=
  two_of_covered (Or.inl ⟨rfl,rfl⟩) covered14

theorem rank23 : TwoTails 2 3 27 :=
  two_of_covered (Or.inr ⟨rfl,rfl⟩) covered23

end IMark.Long.Rank
