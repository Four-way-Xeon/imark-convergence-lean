import IMark.Research.SparseCuts
import IMark.Research.SparseProfile
import IMark.Research.Pointwise

/-!
# Detect every long zero discrepancy by changing only the final seed

Choose the earliest restart whose trajectories can still disagree after
the designated target. The preceding start already agrees there.
Rank at most two implies that this preceding start must in fact forget
in at most 36 or 28 steps. The partitions in SparseCuts then tell us
exactly which pair of legal histories to try at the new start.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a b c d k m n s : Nat} {p q : Nat → Bool}

/-- The NOR layer describing true zero positions. -/
abbrev gates (u v : Nat) := block u v 0

private theorem truth (g : Star u v) (a : Nat) :
    Tracks u v a (gates u v) (bit 0 (value u v)) :=
  zero_tracks (real_follows g.pos.1 g.pos.2 a)

/-- Encode an initial history in chronological order for Sparse.trial.
The packed Rank.frame uses the opposite bit order. -/
private def seedCode (u a : Nat) (p : Nat → Bool) :=
  if u = 1 then pack (p (a+3)) (p (a+2)) (p (a+1)) (p a)
  else pack false (p (a+2)) (p (a+1)) (p a)

private theorem trial_frame (g : Star u v) (x a : Nat) :
    frame u (bit 0 (trial u v a x)) a =
    (if u = 1 then pack (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3)
     else pack false (x.testBit 0) (x.testBit 1) (x.testBit 2)) := by
  have he (i : Nat) (hi : i < v) : bit 0 (trial u v a x) (a+i) = x.testBit i := by
    rw [bit,trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    cases x.testBit i <;> rfl
  have he₀ := he 0 (by have := g.pos; omega)
  rw [Nat.add_zero] at he₀
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [frame, ↓reduceIte]
    rw [he₀,he 1 (by decide),he 2 (by decide),he 3 (by decide)]
  · rw [frame,ite_eq_right (by decide : ¬2 = 1),ite_eq_right (by decide : ¬2 = 1),
      he₀,he 1 (by decide),he 2 (by decide)]

private theorem realize (g : Star u v) (ha : v ≤ a)
    (hp : Tracks u v a (gates u v) p) :
    ∃ f, Legal u v a f ∧ Same (bit 0 f) p a := by
  let f := trial u v a (seedCode u a p)
  have hf : Legal u v a f := trial_legal g.pos.1 g.pos.2 ha _
  refine ⟨f,hf,same_of_frame g (zero_tracks hf.1) hp (Nat.le_refl _) (Nat.le_refl _) ?_⟩
  unfold f
  rw [trial_frame g]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have eq : ∀ x y z w : Bool, let t := pack w z y x
        pack (t.testBit 0) (t.testBit 1) (t.testBit 2) (t.testBit 3) = pack x y z w := by
      decide +kernel
    exact eq _ _ _ _
  · have eq : ∀ x y z : Bool, let t := pack false z y x
        pack false (t.testBit 0) (t.testBit 1) (t.testBit 2) = pack false x y z := by
      decide +kernel
    exact eq _ _ _

/-- At sufficiently large starts legality does not change the local zero test. -/
theorem local_iff (g : Star u v) (ha : v ≤ a) :
    LocalBound u v a c ↔ Agree u v (gates u v) a (a+c) := by
  constructor
  · intro h p q hp hq n hn
    obtain ⟨f,hf,he⟩ := realize g ha hp
    obtain ⟨t,ht,he'⟩ := realize g ha hq
    rw [← he n (by omega), ← he' n (by omega), Bool.eq_iff_iff]
    simpa only [bit, decide_eq_true_eq] using h _ _ hf ht n hn
  · intro h f t hf ht n hn
    have e := h _ _ (zero_tracks hf.1) (zero_tracks ht.1) n hn
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp e

-- The small prefix prevents the first bad start from crossing the
-- legality boundary. The two numerals are checked by Sparse.base_sound.
private def initial (u : Nat) : Window :=
  ⟨0,48,if u = 1 then 181596758610085 else 108958054549603⟩

private def prefixBlock (u m : Nat) : Bool :=
  (signals 6 70 (initial u) (initial u)).testBit (m-6)

private theorem prefix_true (g : Star u v) (h₁ : 6 ≤ m) (h₂ : m < 76) :
    prefixBlock u m = gates u v m := by
  have hp : Known u v (initial u) := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact base_sound (n := 48) (x := 181596758610085) (by decide) (by decide) (by decide +kernel)
    · exact base_sound (n := 48) (x := 108958054549603) (by decide) (by decide) (by decide +kernel)
  have hg := incoming (a := 6) (n := 70) (by decide) (by decide) hp hp
    (by simp [covers, initial]) (by simp [covers, initial])
  apply Bool.eq_iff_iff.mpr
  rw [prefixBlock,hg _ (by omega),Nat.add_sub_cancel' h₁,gates,block,decide_eq_true_eq]
  simp

private theorem initial_agreement (g : Star u v) : Agree u v (gates u v) v 38 := by
  have hg : 3 ≤ v ∧ v ≤ 4 := by unfold Star at g; omega
  have he (a k : Nat) (ha : v ≤ a) (hk : a+k ≤ 38) :
      letters (gates u v) v a k = letters (prefixBlock u) v a k := by
    induction k generalizing a with
    | zero => rfl
    | succ k ih =>
      rw [letters,letters, prefix_true g (by omega) (by omega), ih _ (by omega) (by omega)]
  rw [show 38 = v+(38-v) by omega, ← reset_iff g, ← resets_iff g, he v _ (by omega) (by omega)]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

/-- The true branch guesses zero throughout. The false branch changes
only the last seed to one, with all other seeds left at zero. -/
def probe (u v a : Nat) (z : Bool) : Nat → Nat :=
  if z then guess u v a 0 else trial u v a (2^(v-1)-1)

theorem probe_legal (g : Star u v) (ha : v ≤ a) (z : Bool) :
    Legal u v a (probe u v a z) := by
  cases z
  · exact trial_legal g.pos.1 g.pos.2 ha _
  · exact guess_zero_legal g _

theorem probe_initial (g : Star u v) (z : Bool) (hi : k < v) :
    probe u v a z (a+k) = if k+1 < v ∨ z = true then 0 else 1 := by
  have hg := g.pos
  cases z
  · change trial u v a (2^(v-1)-1) (a+k) = _
    rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left,Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_true_eq, Bool.false_eq_true, or_false]
    split <;> split <;> omega
  · change guess u v a 0 (a+k) = _
    rw [guess,ite_eq_right (by omega),ite_eq_left (Or.inr rfl)]

theorem probe_seed (g : Star u v) (z : Bool) (a : Nat) :
    probe u v a z (a+(v-1)) = (if z then 0 else 1) ∧
    ∀ i, i+1 < v → probe u v a z (a+i) = probe u v a false (a+i) := by
  have hg := g.pos
  constructor
  · rw [probe_initial g z (by omega)]
    simp [show ¬(v-1+1 < v) by omega]
  · intro i hi
    rw [probe_initial g z (by omega),probe_initial g false (by omega)]
    simp [hi]

private theorem probe_frame (g : Star u v) (a : Nat) :
    frame u (bit 0 (probe u v a true)) a = testIndex u v a :=
  zero_guess_frame g a

/-- The paired test, with no shift and with the same target heap. -/
def Test (u v a c : Nat) : Prop :=
  ∀ m, a+c ≤ m → (probe u v a true m = 0 ↔ probe u v a false m = 0)
/-- At the preceding start the zero layer already resets within
36 steps for the first game or 28 for the second. -/
def Previous (u v a : Nat) : Prop :=
  v < a ∧ LocalBound u v (a-1) (width u)

theorem width_range (g : Star u v) :
    8 ≤ width u-1 ∧ v ≤ width u-1 ∧ width u ≤ 36 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem Previous.agree (g : Star u v) (h : Previous u v a) :
    Agree u v (gates u v) (a-1) (a+(width u-1)) := by
  obtain ⟨ha,hl⟩ := h
  have := width_range g
  rw [show a+(width u-1) = a-1+width u by omega]
  exact (local_iff g (by omega)).mp hl

/-- At every such start the paired test completely detects all
remaining disagreements once at most two histories remain. -/
theorem local_test (g : Star u v) (h : Previous u v a) (hc : width u-1 ≤ c) :
    LocalBound u v a c ↔ Test u v a c := by
  have ha := h.1
  have hl (z) := probe_legal g (Nat.le_of_lt ha) z
  constructor
  · exact fun ht => ht _ _ (hl true) (hl false)
  intro ht
  apply (local_iff g (Nat.le_of_lt ha)).mpr
  intro p q hp hq m hm
  have hg := g.pos
  have hw := width_range g
  have h₀ := (h.agree g).extend (Nat.le_refl _) (show a+(width u-1) ≤ m by omega)
  have hr := truth g (a-1)
  obtain ⟨s,hs,hp'⟩ := selector g (by omega) (by omega) h₀ hr
  rcases List.mem_cons.mp hs with hzero|hs
  · subst s
    have all (t : Nat → Bool) (h : Tracks u v a (gates u v) t) :
        t m = bit 0 (value u v) m := by
      apply Classical.byContradiction
      intro ne
      have := (hp' t h).mp ne
      simp at this
    exact (all _ hp).trans (all _ hq).symm
  · have hf := zero_tracks (hl false).1
    have hz := zero_tracks (hl true).1
    have e := inherited g (by omega) (by omega) h₀ hr hf (by
      intro hbad
      rw [bit, (probe_seed g false a).1] at hbad
      contradiction)
    have split := (hp' _ hz).mpr (by
      rw [probe_frame g]
      exact detected g (by omega) (by omega) h₀ hr hs hp')
    have eq : bit 0 (probe u v a true) m = bit 0 (probe u v a false) m := by
      rw [Bool.eq_iff_iff, bit, bit, decide_eq_true_eq, decide_eq_true_eq]
      exact ht m hm
    exact False.elim (split (eq.trans e))

private theorem earliest {P : Nat → Prop} (hp : P n) :
    ∃ i, i ≤ n ∧ P i ∧ ∀ j, j < i → ¬P j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ P j
    · obtain ⟨j,hj,hp⟩ := h
      obtain ⟨i,hi,he,hn⟩ := ih j hj hp
      exact ⟨i,by omega,he,hn⟩
    exact ⟨n,by omega,hp,fun j hj hp => h ⟨j,hj,hp⟩⟩

/-- Any sufficiently late failure goes back to a start with a quickly
settling predecessor. The paired test fails at least as far from its
own start as the original failure. -/
theorem first_failure (g : Star u v) (ht : 38 ≤ m) (hk : k+(width u-1) ≤ m)
    (bad : ¬Agree u v (gates u v) k m) :
    ∃ a, a ≤ k ∧ Previous u v a ∧ ¬Test u v a (m-a) := by
  obtain ⟨a,ha,hbad,first⟩ := earliest (P := fun j => ¬Agree u v (gates u v) j m) bad
  have hv : v < a := by
    apply Nat.lt_of_not_ge
    intro hl
    exact hbad ((initial_agreement g).extend hl ht)
  have hprev := Classical.byContradiction (first (a-1) (by omega))
  have merged : Agree u v (gates u v) (a-1) (a+(width u-1)) := by
    apply Classical.byContradiction
    intro hlate
    exact splice (two_low (j := 0) g (by decide)) (by omega) (by omega) (by omega)
      hlate hbad hprev
  have hp : Previous u v a := by
    refine ⟨hv,(local_iff g (by omega)).mpr ?_⟩
    have := width_range g
    rwa [show a-1+width u = a+(width u-1) by omega]
  refine ⟨a,ha,hp,?_⟩
  intro h
  have hloc := (local_test g hp (by omega : width u-1 ≤ m-a)).mpr h
  have := (local_iff g (Nat.le_of_lt hv)).mp hloc
  rw [Nat.add_sub_cancel' (by omega : a ≤ m)] at this
  exact hbad this

/-- Only one pair at starts following short resets is tested. -/
def BirthTests (u v c : Nat) : Prop := ∀ a, Previous u v a → Test u v a c

private theorem sync_of_tests (g : Star u v) (h : BirthTests u v c) (hc : 38 ≤ c) :
    Sync u v c (gates u v) := by
  intro k
  change Agree u v (gates u v) k (k+c)
  apply Classical.byContradiction
  intro ne
  have := width_range g
  obtain ⟨a,ha,hp,hbad⟩ := first_failure g (by omega) (by omega) ne
  exact hbad fun n hn => h a hp n (by omega)

/-- No additive or multiplicative loss in the uniform zero test. -/
theorem sync_iff_birth (g : Star u v) :
    Sync u v c (gates u v) ↔ BirthTests u v c := by
  constructor
  · intro h a ha
    have hv := Nat.le_of_lt ha.1
    exact ((local_iff g hv).mpr (h a)) _ _ (probe_legal g hv true) (probe_legal g hv false)
  · intro h
    have h' : BirthTests u v (max 38 c) := fun a h₀ n hn => h a h₀ n (by omega)
    have hs := sync_of_tests g h' (by omega)
    have hc : 38 ≤ c := by
      rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have := Long.lower14 _ (bound_of_zero14 hs)
        omega
      · have := Long.lower23 _ (bound_of_zero23 hs)
        omega
    rwa [show max 38 c = c by omega] at hs

/-- The same offset works for every legal seed at every start exactly
when it works for the designated restricted pairs. -/
theorem legal_iff_birth (g : Star u v) :
    (∀ a, LocalBound u v a c) ↔ BirthTests u v c := by
  constructor
  · intro h a ha
    have hv := Nat.le_of_lt ha.1
    exact h a _ _ (probe_legal g hv true) (probe_legal g hv false)
  · intro h a f t hf ht m hm
    have e := (sync_iff_birth g).mpr h a _ _ (zero_tracks hf.1) (zero_tracks ht.1) m hm
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp e

theorem bound_iff_birth (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ c, BirthTests u v c :=
  (bound_iff_zero g).trans (exists_congr fun _ => sync_iff_birth g)
/-- A nonzero last seed is compatible with an earlier start. Hence all
such guesses already agree with true play beyond a short reset. -/
theorem nonzero_last (g : Star u v) (h : Previous u v a) {f : Nat → Nat}
    (hf : Follows u v a f) (hl : f (a+(v-1)) ≠ 0) (hm : a+(width u-1) ≤ m) :
    f m = 0 ↔ value u v m = 0 := by
  have ha := h.1
  have ht := (h.agree g).extend (Nat.le_refl _) hm
  have he := inherited g (by omega) (by omega) ht (truth g (a-1)) (zero_tracks hf) (by
    intro e
    exact False.elim (hl (of_decide_eq_true e)))
  simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp he

private theorem unpad (g : Star u v) (h : BirthTests u v (max 36 c)) :
    Sync u v c (gates u v) := by
  have he := (sync_iff_birth g).mpr h
  have := zero_sync_lower g he
  rwa [show max 36 c = c by omega] at he

/-- Testing the all-zero guess against the true outcome loses no time.
The bound c is exactly the same on both sides. -/
theorem sync_iff_guess (g : Star u v) :
    Sync u v c (gates u v) ↔ ZeroGuess u v c := by
  constructor
  · intro h a n hn
    have e := h a _ _ (zero_tracks (guess_zero_legal g a).1) (truth g a) n hn
    simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp e
  · intro h
    apply unpad g
    intro a hp m hm
    have hw := width_range g
    have h₁ := nonzero_last g hp (probe_legal g (Nat.le_of_lt hp.1) false).1
      (by rw [(probe_seed g false a).1]; decide) (by omega : a+(width u-1) ≤ m)
    exact (h a m (by omega)).trans h₁.symm

/-- The paired comparison can use *any* family of second guesses with
a nonzero last seed, with no cost in the uniform time. -/
theorem sync_iff_other (g : Star u v) {f : Nat → Nat → Nat}
    (hf : ∀ a, v < a → Follows u v a (f a))
    (hl : ∀ a, v < a → f a (a+(v-1)) ≠ 0) :
    Sync u v c (gates u v) ↔
      ∀ a, v < a → ∀ m, a+c ≤ m → (guess u v a 0 m = 0 ↔ f a m = 0) := by
  constructor
  · intro h a ha m hm
    have e := h a _ _ (zero_tracks (guess_zero_legal g a).1) (zero_tracks (hf a ha)) m hm
    simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp e
  · intro h
    apply unpad g
    intro a hp m hm
    have hw := width_range g
    have e := nonzero_last g hp (hf a hp.1) (hl a hp.1) (by omega : a+(width u-1) ≤ m)
    have e' := nonzero_last g hp (probe_legal g (Nat.le_of_lt hp.1) false).1
      (by rw [(probe_seed g false a).1]; decide) (by omega : a+(width u-1) ≤ m)
    exact (h a hp.1 m (by omega)).trans (e.trans e'.symm)

/-- In particular the very same constant zero and one guesses as in
Long.guess suffice, tested only at starts where both are legal. -/
theorem sync_iff_constants (g : Star u v) :
    Sync u v c (gates u v) ↔
      ∀ a, v < a → ∀ m, a+c ≤ m →
        (guess u v a 0 m = 0 ↔ guess u v a 1 m = 0) := by
  apply sync_iff_other g (f := fun a => guess u v a 1)
  · intro a ha
    exact (guess_legal g.pos.1 g.pos.2 (Nat.le_of_lt ha) (Nat.le_refl _)).1
  · intro a ha
    rw [guess,ite_eq_right (by omega)]
    decide

theorem of_guess14 (h : ZeroGuess 1 4 c) :
    PaperBound 1 4 (2*c+205) :=
  bound_of_zero14 ((sync_iff_guess (Or.inl ⟨rfl,rfl⟩)).mpr h)

theorem of_guess23 (h : ZeroGuess 2 3 c) :
    PaperBound 2 3 (2*c+685) :=
  bound_of_zero23 ((sync_iff_guess (Or.inr ⟨rfl,rfl⟩)).mpr h)

end IMark.Long.Sparse
