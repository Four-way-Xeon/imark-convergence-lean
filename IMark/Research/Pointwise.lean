import IMark.Research.ZeroControl
import IMark.Research.Windows

/-!
# Pointwise convergence, with no uniform time assumption

Arbitrarily late short zero resets suffice. The first supplies a time
from which the zero bits agree. After a bounded separation, the second
forces the one bits as well, by the local transfer certificates. A
uniform bound would additionally require bounded gaps between resets.
-/

namespace IMark.Long.Rank

variable {u v a b c d k n m s : Nat} {p q : Nat → Bool} {f : Nat → Nat}

private theorem later_one14 (h : Agree 1 4 (block 1 4 0) b c)
    (hab : a+71 ≤ b) (hbc : b ≤ c) (hp : Tracks 1 4 a (block 1 4 1) p)
    (hm : c+142 ≤ m) : p m = bit 1 (value 1 4) m := by
  let t := 36*((a+39)/36)
  let j := (c-t)/36
  apply Classical.byContradiction
  intro ne
  apply Transfer.long_split (B := t) (by omega) (by omega) (by omega) hp ne j (by omega)
  exact h.extend (by omega) (by omega)

set_option maxRecDepth 2400 in
private theorem later_one23 (h : Agree 2 3 (block 2 3 0) b c)
    (hab : a+555 ≤ b) (hbc : b ≤ c) (hp : Tracks 2 3 a (block 2 3 1) p)
    (hm : c+602 ≤ m) : p m = bit 1 (value 2 3) m := by
  let s := max 8 ((a+38)/36)
  let j := (c-36*s)/36
  apply Classical.byContradiction
  intro ne
  apply Transfer.Local23.Bridge.extend_split diagram23_impossible
    (s := s) (k := j) (by omega) (by omega) hp (by omega) ne
  exact h.extend (by omega) (by omega)

private theorem ones (hf : Follows u v a f) (hab : a ≤ b)
    (h : Same (bit 0 f) (bit 0 (value u v)) b) :
    Tracks u v b (block u v 1) (bit 1 f) := by
  intro n hn
  have e : f n = 0 ↔ value u v n = 0 := by
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp (h n (by omega))
  have hit (xs : List Nat) : mex xs = 1 ↔ mex xs ≠ 0 ∧ 1 ∉ xs := by
    constructor
    · intro h
      exact ⟨by omega, by rw [← h]; exact mex_not_mem xs⟩
    · rintro ⟨h₀,h₁⟩
      have : ¬1 < mex xs := fun h' => h₁ (mem_of_lt_mex h')
      omega
  have step := hf n (by omega)
  rw [step] at e
  apply Bool.eq_iff_iff.mpr
  simp only [bit, block, step, decide_eq_true_eq, hit, List.mem_cons, Bool.not_eq_true',
    Bool.or_eq_false_iff]
  grind

set_option maxRecDepth 2400 in
/-- Two sufficiently separated successful zero intervals give a full
certificate for every start up to the first interval. -/
theorem two_resets (g : Star u v)
    (h₁ : Agree u v (block u v 0) a b) (hab : a ≤ b)
    (h₂ : Agree u v (block u v 0) c d) (hbc : b+555 ≤ c) (hcd : c ≤ d)
    (hf : Follows u v a f) (hm : d+675 ≤ m) : f m = value u v m := by
  have h₀ := h₁ _ _ (zero_tracks hf) (zero_tracks (real_follows g.pos.1 g.pos.2 a))
  have hp := ones hf hab h₀
  have hg := g.pos
  have ht : v ≤ 4 ∧ High.delay u ≤ 73 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  apply follows_of_low (b := d+602) g hf (by omega) _ (by omega)
  intro i hi hval
  by_cases e : value u v i = 0
  · have he := Bool.eq_iff_iff.mp (h₀ i (by omega))
    simp only [bit, decide_eq_true_eq] at he
    exact (he.mpr e).trans e.symm
  have h1 : bit 1 f i = bit 1 (value u v) i := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact later_one14 h₂ (by omega) hcd hp (by omega)
    · exact later_one23 h₂ hbc hcd hp hi
  have he := Bool.eq_iff_iff.mp h1
  simp only [bit, decide_eq_true_eq] at he
  omega

/-- Each fixed start has a common convergence time for all initial
values. The time may depend on the start. -/
def Pointwise (u v : Nat) : Prop :=
  ∀ a, ∃ t, ∀ f, Follows u v a f → ∀ n, t ≤ n → f n = value u v n

/-- This tests only the legal all-zero guess, at all starting heaps. -/
def EventuallyCorrect (u v : Nat) : Prop :=
  ∀ a, ∃ t, ∀ n, t ≤ n → (guess u v a 0 n = 0 ↔ value u v n = 0)

def LateResets (u v : Nat) : Prop :=
  ∀ a, ∃ b, a ≤ b ∧ Reset u v (block u v 0) b (width u)

set_option maxRecDepth 2400 in
theorem pointwise_of_late (g : Star u v) (h : LateResets u v) : Pointwise u v := by
  intro a
  obtain ⟨b,hb,h₁⟩ := h a
  obtain ⟨c,hc,h₂⟩ := h (b+width u+555)
  exact ⟨c+width u+675, fun f hf n hn =>
    two_resets g (((reset_iff g).mp h₁).extend hb (Nat.le_refl _)) (by omega)
      ((reset_iff g).mp h₂) hc (by omega) hf hn⟩

private theorem later_copies (g : Star u v) (h : EventuallyCorrect u v) (a k : Nat) :
    ∃ t, ∀ b, a ≤ b → b ≤ a+k →
      Same (fromBits u v b (block u v 0) (2^v-1)) (bit 0 (value u v)) t := by
  have one (b : Nat) : ∃ t, Same (fromBits u v b (block u v 0) (2^v-1))
      (bit 0 (value u v)) t := by
    obtain ⟨t,ht⟩ := h b
    have he := same_of_frame g (fromBits_tracks g (block u v 0) b (2^v-1))
      (zero_tracks (guess_zero_legal g b).1) (Nat.le_refl b) (Nat.le_refl _)
      (by rw [fromBits_frame g (Nat.sub_lt (Nat.two_pow_pos _) (by decide)), zero_guess_frame g])
    refine ⟨max t b, ?_⟩
    intro i hi
    rw [he i (by omega), Bool.eq_iff_iff]
    simpa only [bit, decide_eq_true_eq] using ht i (by omega)
  induction k with
  | zero =>
    obtain ⟨t,ht⟩ := one a
    exact ⟨t, fun b ha hb => by rwa [show b = a by omega]⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨s,hs⟩ := one (a+(k+1))
    refine ⟨max t s, ?_⟩
    intro b ha hb i hi
    by_cases he : b = a+(k+1)
    · exact he.symm ▸ hs i (by omega)
    exact ht b ha (by omega) i (by omega)

theorem late_of_correct (g : Star u v) (h : EventuallyCorrect u v) : LateResets u v := by
  intro a
  obtain ⟨t,ht⟩ := later_copies g h a (span u)
  let d := t+span u+a+width u
  have e (p) (hp : Tracks u v a (block u v 0) p) : Same p (bit 0 (value u v)) d := by
    obtain ⟨b, ha, hb, he⟩ := OneSeed.captures g (Nat.sub_lt (Nat.two_pow_pos v)
      (by decide : 0 < 1)) _ _ _ hp
    intro n hn
    exact (he n (by omega)).trans (ht b ha hb n (by omega))
  have ha : Agree u v (block u v 0) a d :=
    fun p q hp hq n hn => (e p hp n hn).trans (e q hq n hn).symm
  have hpos : width u - 1 < width u := by unfold width; split <;> omega
  obtain ⟨b, hb, _, he⟩ := (agree_iff_local (two_low (j := 0) g (by decide)) hpos
    (show a+width u ≤ d by omega)).mp ha
  exact ⟨b,hb,(reset_iff g).mpr he⟩

theorem pointwise_iff_correct (g : Star u v) :
    Pointwise u v ↔ EventuallyCorrect u v := by
  constructor
  · intro h a
    obtain ⟨t,ht⟩ := h a
    exact ⟨t, fun n hn => by rw [ht _ (guess_zero_legal g a).1 n hn]⟩
  · exact fun h => pointwise_of_late g (late_of_correct g h)

theorem pointwise_iff_late (g : Star u v) :
    Pointwise u v ↔ LateResets u v :=
  ⟨fun h => late_of_correct g ((pointwise_iff_correct g).mp h), pointwise_of_late g⟩

/-- For these rules, even allowing a different settling time for each
legal seed does not weaken the pointwise question. -/
theorem pointwise_iff_each (g : Star u v) :
    Pointwise u v ↔ ∀ a f, Legal u v a f → ∃ t, ∀ n, t ≤ n → f n = value u v n := by
  constructor
  · intro h a f hf
    obtain ⟨t,ht⟩ := h a
    exact ⟨t, ht f hf.1⟩
  · intro h
    apply (pointwise_iff_correct g).mpr
    intro a
    obtain ⟨t,ht⟩ := h _ _ (guess_zero_legal g a)
    exact ⟨t, fun n hn => by rw [ht n hn]⟩

end IMark.Long.Rank
