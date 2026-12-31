import IMark.Research.LocalReset

/-!
# Reading a reset window as a finite binary word

Enumerate every possible initial history, with the newest bit last in
chronological order (the units bit of the packed history). At the end of
the word there must be precisely one possible history.
-/

namespace IMark.Long.Rank

variable {u v a b k i s : Nat} {B p : Nat → Bool}

/-- The k blocking letters read after the initial window of v guesses. -/
def letters (B : Nat → Bool) (v a : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => B (a+v) :: letters B v (a+1) k

def feed (u v : Nat) (s : Nat) (w : List Bool) : Nat :=
  w.foldl (fun x b => step u v b x) s

/-- A check on a word alone. The all-zero initial history is the reference. -/
def resets (u v : Nat) (w : List Bool) : Bool :=
  (List.range (2^v)).all fun s => feed u v s w == feed u v 0 w

theorem feed_letters (g : Star u v) (hp : Tracks u v a B p) :
    feed u v (frame u p a) (letters B v a k) = frame u p (a+k) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [letters, feed, List.foldl_cons, ← hp.slide g (Nat.le_refl a)]
    simpa only [feed, Nat.add_right_comm a 1 k, Nat.add_succ] using
      ih (a := a+1) (hp.restrict (Nat.le_succ _))

/-- Binary play from an arbitrary packed seed. -/
def fromBits (u v a : Nat) (B : Nat → Bool) (s m : Nat) : Bool :=
  if 0 < u ∧ u < v ∧ a+v ≤ m then
    !(B m || fromBits u v a B s (m-u) || fromBits u v a B s (m-v))
  else s.testBit (a+v-1-m)
termination_by m
decreasing_by all_goals omega

theorem fromBits_tracks (g : Star u v) (B : Nat → Bool) (a s : Nat) :
    Tracks u v a B (fromBits u v a B s) := by
  intro m hm
  rw [fromBits, ite_eq_left ⟨g.pos.1, g.pos.2, hm⟩]

theorem fromBits_frame (g : Star u v) (hs : s < 2^v) :
    frame u (fromBits u v a B s) a = s := by
  have atSeed (m j : Nat) (h : m+j+1 = a+v) :
      fromBits u v a B s m = s.testBit j := by
    rw [fromBits, ite_eq_right (by omega), show a+v-1-m = j by omega]
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h : ∀ t : Fin 16,
        pack (t.val.testBit 3) (t.val.testBit 2) (t.val.testBit 1) (t.val.testBit 0) = t.val :=
      by decide +kernel
    simp only [frame, ↓reduceIte]
    rw [atSeed _ 3 (by omega), atSeed _ 2 (by omega), atSeed _ 1 (by omega),
      atSeed _ 0 (by omega)]
    exact h ⟨s, hs⟩
  · have h : ∀ t : Fin 8,
        pack false (t.val.testBit 2) (t.val.testBit 1) (t.val.testBit 0) = t.val :=
      by decide +kernel
    rw [frame, ite_eq_right (by decide : ¬2 = 1), atSeed _ 2 (by omega),
      atSeed _ 1 (by omega), atSeed _ 0 (by omega)]
    exact h ⟨s, hs⟩

theorem resets_iff (g : Star u v) :
    resets u v (letters B v a k) = true ↔ Reset u v B a k := by
  simp only [resets, List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro h p q hp hq
    rw [← feed_letters g hp, ← feed_letters g hq, h _ (frame_lt g _ _), h _ (frame_lt g _ _)]
  · intro h s hs
    have hz : 0 < 2^v := Nat.two_pow_pos _
    have e := h _ _ (fromBits_tracks g B a s) (fromBits_tracks g B a 0)
    rw [← feed_letters g (fromBits_tracks g B a s), ← feed_letters g (fromBits_tracks g B a 0),
      fromBits_frame g hs, fromBits_frame g hz] at e
    exact e

theorem letters_length (B : Nat → Bool) (a v k : Nat) : (letters B v a k).length = k := by
  induction k generalizing a <;> simp_all [letters]

/-- An executable search across the r+1 possible starting positions. -/
def found (u v : Nat) (B : Nat → Bool) (a k r : Nat) : Bool :=
  (List.range (r+1)).any fun j => resets u v (letters B v (a+j) k)

theorem found_iff (g : Star u v) {r : Nat} :
    found u v B a k r = true ↔
      ∃ c, a ≤ c ∧ c ≤ a+r ∧ Reset u v B c k := by
  simp only [found, List.any_eq_true, List.mem_range, resets_iff g]
  constructor
  · rintro ⟨j, hj, e⟩
    exact ⟨a+j, by omega, by omega, e⟩
  · rintro ⟨c, hc, hc', e⟩
    exact ⟨c-a, by omega, by rwa [Nat.add_sub_cancel' hc]⟩

end IMark.Long.Rank
