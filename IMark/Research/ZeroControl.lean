import IMark.Research.OneSeed
import IMark.Research.Transfer14
import IMark.Research.Transfer23

/-!
# One seed, one bit

For each starred row, choose any fixed initial binary window. Restart
that same window at successive heaps. It suffices to compare the zero
bits of these consecutive runs. Equivalently, restart the all-zero
Grundy seed and compare only its losing positions to true play.
-/

namespace IMark.Long.Rank

variable {u v a c k n s : Nat} {p q : Nat → Bool}

theorem bound_iff_zero (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ c, Sync u v c (block u v 0) := by
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact bound_iff_zero14
  · exact bound_iff_zero23

/-- The fixed seed is arbitrary. Each comparison uses only that one
seed, restarted at a and at a+1, against the identical division data. -/
theorem bound_iff_adjacent (g : Star u v) (hs : s < 2^v) :
    (∃ c, PaperBound u v c) ↔ ∃ k, OneSeed.Adjacent u v s k (block u v 0) :=
  (bound_iff_zero g).trans (OneSeed.sync_iff_adjacent g hs)

private theorem true_zero (g : Star u v) (a : Nat) :
    Tracks u v a (block u v 0) (bit 0 (value u v)) :=
  zero_tracks (real_follows g.pos.1 g.pos.2 a)

/-- For a single fixed seed, compare only with the true outcome. -/
def CorrectBit (u v s k : Nat) : Prop :=
  ∀ a, Same (fromBits u v a (block u v 0) s) (bit 0 (value u v)) (a+k)

theorem correct_of_bound (g : Star u v) (h : PaperBound u v c) :
    CorrectBit u v s c :=
  fun a => zero_of_bound g h a _ _ (fromBits_tracks g _ _ _) (true_zero g a)

theorem sync_of_correct (g : Star u v) (hs : s < 2^v) (h : CorrectBit u v s c) :
    Sync u v (span u+c) (block u v 0) := by
  intro a p q hp hq n hn
  have e (p) (hp : Tracks u v a (block u v 0) p) : p n = bit 0 (value u v) n := by
    obtain ⟨b, _, hb, eq⟩ := OneSeed.captures g hs _ a p hp
    exact (eq n (by omega)).trans (h b n (by omega))
  exact (e p hp).trans (e q hq).symm

theorem bound_iff_correct (g : Star u v) (hs : s < 2^v) :
    (∃ c, PaperBound u v c) ↔ ∃ k, CorrectBit u v s k := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_, correct_of_bound g h⟩
  · rintro ⟨c,h⟩
    exact (bound_iff_zero g).mpr ⟨_, sync_of_correct g hs h⟩

/-- The concrete, legal all-zero seed from the paper's game model. -/
def ZeroGuess (u v c : Nat) : Prop :=
  ∀ a n, a+c ≤ n → (guess u v a 0 n = 0 ↔ value u v n = 0)

theorem guess_zero_legal (g : Star u v) (a : Nat) : Legal u v a (guess u v a 0) := by
  constructor
  · intro m hm
    rw [guess, ite_eq_left ⟨g.pos.1, g.pos.2, hm⟩]
  · intro m _ hm
    rw [guess, ite_eq_right (by omega)]
    exact Nat.zero_le _

theorem zero_guess_frame (g : Star u v) (a : Nat) :
    frame u (bit 0 (guess u v a 0)) a = 2^v-1 := by
  have h (n : Nat) (hn : n < a+v) : bit 0 (guess u v a 0) n = true := by
    rw [bit, guess, ite_eq_right (by omega)]
    rfl
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [frame, ↓reduceIte]
    rw [h a (by omega), h (a+1) (by omega), h (a+2) (by omega), h (a+3) (by omega)]
    rfl
  · rw [frame, ite_eq_right (by decide : ¬2 = 1), h a (by omega),
      h (a+1) (by omega), h (a+2) (by omega)]
    rfl

theorem correct_iff_guess (g : Star u v) :
    CorrectBit u v (2^v-1) c ↔ ZeroGuess u v c := by
  have e (a n : Nat) (hn : a+c ≤ n) :
      fromBits u v a (block u v 0) (2^v-1) n = bit 0 (guess u v a 0) n :=
    same_of_frame g (fromBits_tracks g _ _ _) (zero_tracks (guess_zero_legal g a).1)
      (Nat.le_refl a) (Nat.le_add_right _ _)
      (by rw [fromBits_frame g (Nat.sub_lt (Nat.two_pow_pos _) (by decide)), zero_guess_frame g]) n hn
  unfold CorrectBit Same ZeroGuess
  apply forall_congr'
  intro a
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hn
  rw [e a n hn, Bool.eq_iff_iff]
  simp only [bit, decide_eq_true_eq]

theorem bound_iff_guess (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ c, ZeroGuess u v c := by
  rw [bound_iff_correct g (Nat.sub_lt (Nat.two_pow_pos v) (by decide : 0 < 1))]
  exact exists_congr fun _ => correct_iff_guess g

theorem of_guess14 (h : ZeroGuess 1 4 c) :
    PaperBound 1 4 (2*c+225) := by
  have g : Star 1 4 := Or.inl ⟨rfl,rfl⟩
  have z : Sync 1 4 (10+c) (block 1 4 0) := sync_of_correct g
    (by decide : 2^4-1 < 2^4) ((correct_iff_guess g).mpr h)
  rw [show 2*c+225 = 2*(10+c)+205 by omega]
  exact bound_of_zero14 z

theorem of_guess23 (h : ZeroGuess 2 3 c) :
    PaperBound 2 3 (2*c+697) := by
  have g : Star 2 3 := Or.inr ⟨rfl,rfl⟩
  have z : Sync 2 3 (6+c) (block 2 3 0) := sync_of_correct g
    (by decide : 2^3-1 < 2^3) ((correct_iff_guess g).mpr h)
  rw [show 2*c+697 = 2*(6+c)+685 by omega]
  exact bound_of_zero23 z

end IMark.Long.Rank
