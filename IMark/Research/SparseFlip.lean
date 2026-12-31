import IMark.Research.SparseTrichotomy

/-!
# A reversed final seed and two explicit boundary words

The checker verifies two representative traces and the routing of all
eight or sixteen initial histories. At the terminal observation the zero
indicator is the complement of the final seed indicator. The following
three or four indicators form one common window. The checks on the two
boundary words are independent of the choice of initial history.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a n c k x y ds : Nat}

/-- A word in chronological order, with its first letter in the low bit. -/
def Reads (u v b k w : Nat) : Prop :=
  ∀ i, i < k → gates u v (b+i) = w.testBit i

/-- Parameters of the witnesses. These are tested by the checker. -/
def cut (u : Nat) : Nat := if u = 1 then 6 else 10
def suffixBits (u : Nat) : Nat := if u = 1 then 4 else 0
def back (u : Nat) : Nat := if u = 1 then 17 else 0
def rightSize (u : Nat) : Nat := if u = 1 then 20 else 3
def rightBits (u : Nat) : Nat := if u = 1 then 172041 else 7
def Allowed (u k : Nat) : Prop := if u = 1 then k = 73 else k = 1601 ∨ k = 515

/-- The eight indicators ending at the final discrepancy. The oldest
bit occupies the units place. The argument z is the final seed bit. -/
def recentBits (u k : Nat) (z : Bool) : Nat :=
  if u = 1 then (if z then 41 else 165)
  else if k = 1601 then (if z then 24 else 134)
  else (if z then 49 else 198)

/-- The two windows recording a true division follower and the
complete behaviour of every initial numerical history. -/
structure Flip (u v a n k : Nat) : Prop where
  game : Star u v
  valid : 6 ≤ a ∧ 32 ≤ n
  code : Allowed u k
  left : Reads u v (a+(v-1)) (cut u+1) k
  right : Reads u v (a+(n-back u)) (rightSize u) (rightBits u)
  inverse : ∀ f, Follows u v a f →
    (f (a+(n-1)) = 0 ↔ f (a+(v-1)) ≠ 0)
  history : ∀ f, Follows u v a f → ∀ i, i < 8 →
    ((recentBits u k (decide (f (a+(v-1)) = 0))).testBit i = true ↔
      f (a+(n-8+i)) = 0)
  suffix : ∀ f, Follows u v a f → ∀ i, i < v →
    ((suffixBits u).testBit i = true ↔ f (a+n+i) = 0)
  split : ∀ f g, Follows u v a f → Follows u v a g →
    (f (a+(v-1)) = 0 ↔ g (a+(v-1)) = 0) →
    ∀ m, a+cut u ≤ m → (f m = 0 ↔ g m = 0)

abbrev Flip23 (a n k : Nat) := Flip 2 3 a n k
abbrev Flip14 (a n : Nat) := Flip 1 4 a n 73

theorem Flip23.clear (h : Flip23 a n k) (f : Nat → Nat)
    (hf : Follows 2 3 a f) (i : Nat) (hi : i < 3) : f (a+n+i) ≠ 0 := by
  rw [ne_eq,← h.suffix f hf i hi]
  simp [suffixBits]

theorem Flip.tail (h : Flip u v a n k) (f g : Nat → Nat)
    (hf : Follows u v a f) (hg : Follows u v a g) :
    ∀ m, a+n ≤ m → (f m = 0 ↔ g m = 0) := by
  apply propagate h.game.pos.1 h.game.pos.2 hf hg
  intro j hj
  rw [← Nat.add_assoc]
  exact (h.suffix f hf j hj).symm.trans (h.suffix g hg j hj)

theorem Flip.exact (h : Flip u v a n k) : Exact u v a n := by
  have := h.valid
  have g := h.game
  unfold Star at g
  intro c
  constructor
  · intro hc
    by_cases hn : n ≤ c
    · exact hn
    have hz := guess_zero_legal h.game a
    have ho := guess_legal h.game.pos.1 h.game.pos.2 (by omega : v ≤ a) (Nat.le_refl 1)
    have he := hc _ _ hz ho (a+(n-1)) (by omega)
    rw [h.inverse _ hz.1,h.inverse _ ho.1,guess,ite_eq_right (by omega),
      guess,ite_eq_right (by omega)] at he
    exact False.elim ((he.mpr Nat.one_ne_zero) rfl)
  · intro hc f g hf hg m hm
    exact h.tail f g hf.1 hg.1 m (by omega)

theorem Flip.lower (h : Flip u v a n k) (c : Nat) (hc : PaperBound u v c) : n ≤ c := by
  apply (h.exact c).mp
  intro f g hf hg m hm
  rw [hc.tail h.game.pos.1 h.game.pos.2 hf hg hm]

/-- The incoming gate forces the last seed of true play to be nonzero,
so the terminal observation is a genuine losing heap. -/
theorem Flip.truth (h : Flip u v a n k) : value u v (a+(n-1)) = 0 := by
  have := h.valid
  have g := h.game.pos
  have hs : k.testBit 0 = true := by
    have hw := h.code
    unfold Allowed at hw
    split at hw
    · subst k; decide
    · rcases hw with rfl|rfl <;> decide
  have hb : 0 ∈ divValues u v (a+(v-1)) :=
    of_decide_eq_true ((h.left 0 (Nat.succ_pos _)).trans hs)
  rw [h.inverse _ (real_follows g.1 g.2 a)]
  rw [real_follows g.1 g.2 0 _ (by omega),ne_eq,mex_eq_zero_iff]
  simp [hb]

private theorem read_letters {w b i : Nat} (h : Reads u v (b+v) k w) (hi : i+c ≤ k) :
    letters (gates u v) v (b+i) c = letters w.testBit 0 i c := by
  induction c generalizing i with
  | zero => rfl
  | succ c ih =>
    rw [letters,letters,show b+i+v = b+v+i by omega,h _ (by omega),Nat.add_zero i,
      Nat.add_assoc b i 1,ih (by omega)]

private theorem both_tests (g : Star u v) (hk : Allowed u k) :
    resets u v (letters k.testBit 0 0 (cut u)) = false ∧
    resets u v (letters k.testBit 0 0 (cut u+1)) = true := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change k = 73 at hk
    subst k
    decide +kernel
  · change k = 1601 ∨ k = 515 at hk
    rcases hk with rfl|rfl <;> decide +kernel

/-- Moving the start one step left reduces the waiting time to 7 or 11. -/
theorem Flip.before (h : Flip u v a n k) : Exact u v (a-1) (cut u+1) := by
  have := h.valid
  have g := h.game
  unfold Star at g
  have hh : Reads u v (a-1+v) (cut u+1) k := by
    rw [show a-1+v = a+(v-1) by omega]
    exact h.left
  have hr (j : Nat) (hj : j ≤ cut u+1) :
      LocalBound u v (a-1) j ↔ resets u v (letters k.testBit 0 0 j) = true := by
    rw [local_iff h.game (by omega),← reset_iff h.game,← resets_iff h.game]
    exact iff_of_eq (congrArg (fun l => resets u v l = true)
      (read_letters (i := 0) hh (by omega : 0+j ≤ cut u+1)))
  obtain ⟨hn,hp⟩ := both_tests h.game h.code
  intro c
  constructor
  · intro hc
    by_cases he : cut u+1 ≤ c
    · exact he
    have bad := (hr (cut u) (by omega)).mp (hc.weaken (by omega))
    rw [hn] at bad
    contradiction
  · exact fun he => ((hr _ (Nat.le_refl _)).mpr hp).weaken he

/-- Check both endpoints of the word and the long representatives. -/
def flipOK (u v n k ds x y : Nat) (rows : List Nat) : Bool :=
  decide (32 ≤ n) && ((ds >>> (v-1)) % 2^(cut u+1) == k) &&
  ((ds >>> (n-back u)) % 2^(rightSize u) == rightBits u) &&
  routeOK u v (cut u) ds (route v x y) rows &&
  runOK u v (n+v) ds x && runOK u v (n+v) ds y &&
  !x.testBit (n-1) && y.testBit (n-1) &&
  (x >>> n == suffixBits u) && (y >>> n == suffixBits u) &&
  ((x >>> (n-8)) % 2^8 == recentBits u k true) &&
  ((y >>> (n-8)) % 2^8 == recentBits u k false)

private theorem read_bits {w i : Nat} (hd : Gates u v a (n+v) ds)
    (hi : i+k ≤ n+v) (he : (ds >>> i) % 2^k = w) : Reads u v (a+i) k w := by
  intro j hj
  rw [← he,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight, Nat.add_assoc]
  simp only [hj,decide_true,Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  rw [hd _ (by omega),gates,block,decide_eq_true_eq]
  simp

private theorem flip_sound {rows : List Nat} (g : Star u v) (hc : Allowed u k)
    (ha : 6 ≤ a) (hd : Gates u v a (n+v) ds) (h : flipOK u v n k ds x y rows = true) :
    Flip u v a n k := by
  simp only [flipOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn,hl⟩,hr⟩,hw⟩,hx⟩,hy⟩,h₀⟩,h₁⟩,xe⟩,ye⟩,xs⟩,ys⟩ := h
  have hh : cut u+8 ≤ n ∧ n-back u + rightSize u ≤ n+v := by
    unfold cut back rightSize
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> omega
  have hg := g.pos
  have classify (f : Nat → Nat) (hf : Follows u v a f) :
      ∃ s : Nat, (s.testBit (v-1) = true ↔ f (a+(v-1)) = 0) ∧
        ∀ i, cut u ≤ i → i < n+v → ((route v x y s).testBit i = true ↔ f (a+i) = 0) := by
    obtain ⟨s,_,hs,h'⟩ := route_sound hg.1 hg.2 hd (by omega) hw hf
    have hrun : runOK u v (n+v) ds (route v x y s) = true := by
      unfold route
      split <;> assumption
    exact ⟨s,hs _ (by omega),fun _ h₁ h₂ => run_sound hg.1 hg.2 hd hrun hf h' h₂ h₁⟩
  refine ⟨g,⟨ha,hn⟩,hc,read_bits hd (by omega) hl,read_bits hd (by omega) hr,?_,?_,?_,?_⟩
  · intro f hf
    obtain ⟨s,hs,h'⟩ := classify f hf
    rw [← h' (n-1) (by omega) (by omega),ne_eq,← hs,route]
    cases s.testBit (v-1) <;> simp [h₀,h₁]
  · intro f hf i hi
    obtain ⟨s,hs,h'⟩ := classify f hf
    have he : s.testBit (v-1) = decide (f (a+(v-1)) = 0) := by
      rw [Bool.eq_iff_iff,decide_eq_true_eq]
      exact hs
    have heq : (route v x y s >>> (n-8)) % 2^8 =
        recentBits u k (decide (f (a+(v-1)) = 0)) := by
      rw [← he,route]
      cases s.testBit (v-1)
      · exact ys
      · exact xs
    rw [← heq,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
    simp only [hi,decide_true,Bool.true_and]
    exact h' _ (by omega) (by omega)
  · intro f hf i hi
    obtain ⟨s,_,h'⟩ := classify f hf
    rw [Nat.add_assoc,← h' (n+i) (by omega) (by omega),← Nat.testBit_shiftRight,route]
    split <;> simp [xe,ye]
  · intro f t hf ht he
    obtain ⟨s,hs,fs⟩ := classify f hf
    obtain ⟨q,hq,qt⟩ := classify t ht
    have heq := Bool.eq_iff_iff.mpr (hs.trans (he.trans hq.symm))
    apply propagate hg.1 hg.2 hf ht
    intro j hj
    rw [← fs (cut u+j) (by omega) (by omega), ← qt (cut u+j) (by omega) (by omega)]
    simp only [route,heq]

/-- Two representative traces, with a short routing certificate. -/
structure Observation where
  x : Nat
  y : Nat
  rows : List Nat

def Observation.check (o : Observation) (u v a n k : Nat) (p q : Window) : Bool :=
  let b := a-a%6
  let w := n+v+a%6
  covers b w 2 p && covers b w 3 q &&
    flipOK u v n k (signals b w p q >>> (a%6)) o.x o.y o.rows

theorem Observation.sound {o : Observation} {p q : Window} (g : Star u v) (hc : Allowed u k)
    (ha : 6 ≤ a) (hp : Known u v p) (hq : Known u v q) (h : o.check u v a n k p q = true) :
    Flip u v a n k := by
  simp only [Observation.check,Bool.and_eq_true] at h
  obtain ⟨⟨h₂,h₃⟩,hk⟩ := h
  have hg := incoming (by omega) (by omega) hp hq h₂ h₃
  apply flip_sound g hc ha _ hk
  intro i hi
  rw [Nat.testBit_shiftRight,hg _ (by omega),show a-a%6+(a%6+i) = a+i by omega]

end IMark.Long.Sparse
