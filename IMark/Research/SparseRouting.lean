import IMark.Research.SparseBirth

/-!
# A closed formula for the surviving zero trajectories

Suppose the previous start has settled within its short reset width.
For every possible initial history, a Boolean predicate selects either
the true zero sequence or the one from guessing zero throughout. The
selection is made once at the start and is valid along the entire tail.
When both outputs coincide, either selection is harmless.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a k i j m s : Nat} {B p q : Nat → Bool} {f t : Nat → Nat}

/-- The three possible nonconstant distinguishing masks in the first
game are determined by just two bits of the division input. -/
def maskAt (u v a : Nat) : Nat :=
  if u = 1 then
    if gates u v (a+6) then 0xAAAA else
    if gates u v (a+5) then 0x8888 else 0x8A8A
  else 0xAA

private theorem collision (g : Star u v) (hm : a+k ≤ m)
    (hi : i < 2^v) (hj : j < 2^v)
    (h : ∀ p, Tracks u v a B p → (p m ≠ q m ↔ s.testBit (frame u p a) = true))
    (he : feed u v i (letters B v a k) = feed u v j (letters B v a k)) :
    s.testBit i = s.testBit j := by
  have hp := fromBits_tracks g B a i
  have ht := fromBits_tracks g B a j
  have ei := fromBits_frame (B := B) (a := a) g hi
  have ej := fromBits_frame (B := B) (a := a) g hj
  have e₁ := h _ hp
  have e₂ := h _ ht
  rw [ei] at e₁
  rw [ej] at e₂
  rw [← ei, ← ej, feed_letters g hp, feed_letters g ht] at he
  apply Bool.eq_iff_iff.mpr
  rw [← e₁, ← e₂, same_of_frame g hp ht (by omega) (Nat.le_refl _) he m hm]

private theorem triples : ∀ a b c : Bool,
    ((c = true ∨ b = false) → feed 1 4 1 [a,b,c] = feed 1 4 3 [a,b,c]) ∧
    (c = true → feed 1 4 5 [a,b,c] = feed 1 4 7 [a,b,c]) ∧
    (b = true → feed 1 4 1 [a,b,c] = feed 1 4 5 [a,b,c]) := by
  decide +kernel

private theorem quadruple : ∀ a b d : Bool,
    feed 1 4 5 [a,b,false,d] = feed 1 4 12 [a,b,false,d] := by decide +kernel

private theorem unique_mask (g : Star u v) (hm : a+8 ≤ m) (hs : s ∈ remaining u)
    (h : ∀ p, Tracks u v a (gates u v) p →
      (p m ≠ q m ↔ s.testBit (frame u p a) = true)) : s = maskAt u v a := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have g : Star 1 4 := Or.inl ⟨rfl,rfl⟩
    have h₃ := triples (gates 1 4 (a+4)) (gates 1 4 (a+5)) (gates 1 4 (a+6))
    have collide {i j : Nat} (hi : i < 16) (hj : j < 16)
        (he : feed 1 4 i [gates 1 4 (a+4),gates 1 4 (a+5),gates 1 4 (a+6)] =
              feed 1 4 j [gates 1 4 (a+4),gates 1 4 (a+5),gates 1 4 (a+6)]) :
        s.testBit i = s.testBit j :=
      collision (k := 3) g (by omega) hi hj h he
    simp only [maskAt,↓reduceIte]
    simp [remaining] at hs
    rcases hs with rfl|rfl|rfl
    · cases e : gates 1 4 (a+6)
      · have he : feed 1 4 5 (letters (gates 1 4) 4 a 4) =
            feed 1 4 12 (letters (gates 1 4) 4 a 4) := by
          simp only [letters, show a+1+1+4 = a+6 by omega, e]
          exact quadruple _ _ _
        have bad := collision g (by omega) (by decide) (by decide) h he
        exact False.elim ((by decide : (0xAAAA : Nat).testBit 5 ≠ (0xAAAA : Nat).testBit 12) bad)
      · rfl
    · have ne : ¬(gates 1 4 (a+6) = true ∨ gates 1 4 (a+5) = false) := by
        intro ht
        have bad := collide (by decide) (by decide) (h₃.1 ht)
        exact (by decide : (0x8888 : Nat).testBit 1 ≠ (0x8888 : Nat).testBit 3) bad
      cases e : gates 1 4 (a+6) <;> cases d : gates 1 4 (a+5) <;> simp_all
    · have ne₁ : gates 1 4 (a+6) ≠ true := by
        intro ht
        have bad := collide (by decide) (by decide) (h₃.2.1 ht)
        exact (by decide : (0x8A8A : Nat).testBit 5 ≠ (0x8A8A : Nat).testBit 7) bad
      have ne₂ : gates 1 4 (a+5) ≠ true := by
        intro ht
        have bad := collide (by decide) (by decide) (h₃.2.2 ht)
        exact (by decide : (0x8A8A : Nat).testBit 1 ≠ (0x8A8A : Nat).testBit 5) bad
      rw [ite_eq_right ne₁,ite_eq_right ne₂]
  · simpa [remaining,maskAt] using hs

/-- Select the all-zero-guess trajectory from a Boolean initial history.
In the second game only the last bit is used. -/
def chooseZero (u v a : Nat) (p : Nat → Bool) : Bool :=
  if u = 1 then
    p (a+3) && (gates u v (a+6) || p (a+2) ||
      (!gates u v (a+5) && !p (a+1)))
  else p (a+2)

theorem chooseZero_eq (g : Star u v) (a : Nat) (p : Nat → Bool) :
    (maskAt u v a).testBit (frame u p a) = chooseZero u v a p := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have he : ∀ b c x y z w : Bool,
        ((if c then 0xAAAA else if b then 0x8888 else 0x8A8A) : Nat).testBit
          (pack x y z w) = (w && (c || z || (!b && !y))) := by decide +kernel
    exact he _ _ _ _ _ _
  · have he : ∀ x y z : Bool, (0xAA : Nat).testBit (pack false x y z) = z := by
      decide +kernel
    exact he _ _ _

/-- The selection formula holds simultaneously at all subsequent
positions. No assumption about eventual synchronization is used. -/
theorem routing (g : Star u v) (ha : Previous u v a)
    (hp : Tracks u v a (gates u v) p) :
    Same p (if chooseZero u v a p then bit 0 (guess u v a 0) else bit 0 (value u v))
      (a+(width u-1)) := by
  intro m hm
  have hv := ha.1
  have hw := width_range g
  have ht := (ha.agree g).extend (Nat.le_refl _) hm
  have hr := zero_tracks (real_follows (u := u) (v := v) g.pos.1 g.pos.2 (a-1))
  have hz := zero_tracks (guess_zero_legal g a).1
  obtain ⟨s,hs,hp'⟩ := selector g (by omega) (by omega) ht hr
  rcases List.mem_cons.mp hs with he | hs
  · subst s
    have all (t) (hh : Tracks u v a (gates u v) t) : t m = bit 0 (value u v) m := by
      apply Classical.byContradiction
      intro ne
      have := (hp' _ hh).mp ne
      simp at this
    split
    · exact (all _ hp).trans (all _ hz).symm
    · exact all _ hp
  · have hs' := eliminate g (by omega) (by omega) ht hr hs hp'
    have ee := unique_mask g (by omega) hs' hp'
    have neq := (hp' _ hz).mpr (by
      rw [zero_guess_frame g]
      exact detected g (by omega) (by omega) ht hr hs hp')
    have criterion := hp' _ hp
    rw [ee,chooseZero_eq g] at criterion
    cases h : chooseZero u v a p
    · simp [h] at criterion
      exact criterion
    · simp [h] at criterion
      have equal : ∀ x y z : Bool, x ≠ z → y ≠ z → x = y := by decide
      exact equal _ _ _ criterion neq

/-- The same formula for unconstrained numerical mex guesses. -/
theorem outcome (g : Star u v) (ha : Previous u v a) (hf : Follows u v a f)
    (hm : a+(width u-1) ≤ m) :
    f m = 0 ↔ (if chooseZero u v a (bit 0 f) then guess u v a 0 m else value u v m) = 0 := by
  have he := routing g ha (zero_tracks hf) m hm
  split <;> rename_i h
  · rw [ite_eq_left h] at he
    simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp he
  · rw [ite_eq_right h] at he
    simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp he

/-- A zero-test error occurs exactly on the all-zero branch and at a
heap where the all-zero guess itself makes a zero-test error. -/
theorem error_iff (g : Star u v) (ha : Previous u v a) (hf : Follows u v a f)
    (hm : a+(width u-1) ≤ m) :
    (¬(f m = 0 ↔ value u v m = 0)) ↔
      chooseZero u v a (bit 0 f) = true ∧ ¬(guess u v a 0 m = 0 ↔ value u v m = 0) := by
  rw [outcome g ha hf hm]
  cases chooseZero u v a (bit 0 f) <;> simp

/-- A split between arbitrary guesses depends on just their two
choices and one comparison of the all-zero guess with true play. -/
theorem disagreement_iff (g : Star u v) (ha : Previous u v a)
    (hf : Follows u v a f) (ht : Follows u v a t) (hm : a+(width u-1) ≤ m) :
    (¬(f m = 0 ↔ t m = 0)) ↔
      chooseZero u v a (bit 0 f) ≠ chooseZero u v a (bit 0 t) ∧
      ¬(guess u v a 0 m = 0 ↔ value u v m = 0) := by
  rw [outcome g ha hf hm,outcome g ha ht hm]
  cases chooseZero u v a (bit 0 f) <;> cases chooseZero u v a (bit 0 t) <;> simp [iff_comm]
/-- The fresh history with last bit true and every earlier bit false
is available to the preceding start whenever the last gate is absent.
In that case a lasting error can only use the middle selector 0x8888. -/
theorem first_gate (g : Star u v) (ha : Previous u v a) (hm : a+(width u-1) ≤ m)
    (he : ¬(guess u v a 0 m = 0 ↔ value u v m = 0)) :
    gates u v (a+(v-1)) = true ∨
      (u = 1 ∧ gates u v (a+5) = true ∧ gates u v (a+6) = false) := by
  by_cases hb : gates u v (a+(v-1)) = true
  · exact Or.inl hb
  have hv := ha.1
  have hg := g.pos
  have ht := (ha.agree g).extend (Nat.le_refl _) hm
  have hr := zero_tracks (real_follows (u := u) (v := v) g.pos.1 g.pos.2 (a-1))
  let p := fromBits u v a (gates u v) 1
  have hp : Tracks u v a (gates u v) p := fromBits_tracks g _ _ _
  have fresh (i : Nat) (hi : i < v) : p (a+i) = decide (i+1 = v) := by
    unfold p
    rw [fromBits,ite_eq_right (by omega)]
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rw [show a+4-1-(a+i) = 3-i by omega]
      rcases this with rfl|rfl|rfl|rfl <;> decide
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rw [show a+3-1-(a+i) = 2-i by omega]
      rcases this with rfl|rfl|rfl <;> decide
  have hi := inherited g (by omega) (by omega) ht hr hp (by
    intro _
    refine ⟨by simpa using hb,?_⟩
    rw [show a+(v-1)-u = a+(v-1-u) by omega,fresh _ (by omega)]
    simp [show v-1-u+1 ≠ v by omega])
  have hq : chooseZero u v a p ≠ true := by
    intro he'
    have hz := routing g ha hp m hm
    rw [ite_eq_left he'] at hz
    exact he (by simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp (hz.symm.trans hi))
  right
  unfold chooseZero at hq
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [ite_eq_left rfl,fresh 3 (by decide),fresh 2 (by decide),fresh 1 (by decide)] at hq
    simp at hq
    exact ⟨rfl,hq.2,hq.1⟩
  · rw [ite_eq_right (by decide : ¬ 2 = 1),fresh 2 (by decide)] at hq
    contradiction
def Trigger (u v a : Nat) : Prop :=
  gates u v (a+(v-1)) = true ∨
    (u = 1 ∧ gates u v (a+5) = true ∧ gates u v (a+6) = false)

/-- The exact same offset suffices when checking only the all-zero
guess, and only after short resets satisfying the division test.
For the second game the last seed must be a division gate. -/
theorem trigger_iff (g : Star u v) {c : Nat} :
    Sync u v c (gates u v) ↔
    ∀ a, Previous u v a → Trigger u v a →
      ∀ m, a+c ≤ m → (guess u v a 0 m = 0 ↔ value u v m = 0) := by
  constructor
  · intro h a _ _
    exact (sync_iff_guess g).mp h a
  · intro h
    have hw := width_range g
    have h' : BirthTests u v (max 36 c) := by
      intro a ha m hm
      have h₁ := nonzero_last g ha (probe_legal g (Nat.le_of_lt ha.1) false).1
        (by rw [(probe_seed g false a).1]; decide) (by omega : a+(width u-1) ≤ m)
      refine Iff.trans ?_ h₁.symm
      change guess u v a 0 m = 0 ↔ value u v m = 0
      apply Classical.byContradiction
      intro ne
      exact ne (h a ha (first_gate g ha (by omega) ne) m (by omega))
    have hs := (sync_iff_birth g).mpr h'
    have := zero_sync_lower g hs
    rwa [show max 36 c = c by omega] at hs

end IMark.Long.Sparse
