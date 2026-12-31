import IMark.Research.SparseRouting
import IMark.Research.SparseTrichotomy
import IMark.Research.Tracks

/-!
# Locating the first permanent split given the last true multiple of five

Suppose `L` is the largest multiple of five whose true value is zero.
Then the final division gate on this ray is exactly `3*L`. A restart
ending its initial history there already splits permanently. The same
single test heap, `3*L+35` or `3*L+25`, works for every earlier history.
All results below are conditional. They do not assert that `L` exists.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a b L m n k : Nat} {f : Nat → Nat}

/-- Last true zero on the multiples of five. -/
def LastFive (u v L : Nat) : Prop :=
  5 ∣ L ∧ value u v L = 0 ∧ ∀ m, L < m → 5 ∣ m → value u v m ≠ 0

/-- Last division that reaches a true zero from a multiple of five. -/
def LastGate (u v n : Nat) : Prop :=
  5 ∣ n ∧ 0 ∈ divValues u v n ∧ ∀ m, n < m → 5 ∣ m → 0 ∉ divValues u v m

theorem LastFive.lower (g : Star u v) (h : LastFive u v L) : 5 ≤ L := by
  have hz : value u v 5 = 0 := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  by_cases hlt : L < 5
  · exact False.elim (h.2.2 5 hlt (by decide) hz)
  omega

private theorem triple (hn : 0 < n) (hz : value u v n = 0) :
    0 ∈ divValues u v (3*n) := by
  exact List.mem_map.mpr ⟨n,mem_divisions.mpr
    ⟨3,by decide,by decide,by omega,by omega,by omega⟩,hz⟩

theorem LastFive.gate (g : Star u v) (h : LastFive u v L) : LastGate u v (3*L) := by
  have := h.lower g
  refine ⟨by have := h.1; omega, triple (by omega) h.2.1, ?_⟩
  intro m hm hd hit
  rcases IMark.Long.Tracks.gate_cases hit with e|e <;>
    exact h.2.2 _ (by omega) (by omega) e.2

/-- Recovering the last center from the last gate is exact. A gate
caused by division by two would have a later companion. -/
theorem LastGate.center (h : LastGate u v n) :
    ∃ L, n = 3*L ∧ LastFive u v L := by
  have hd := h.1
  have hn : 0 < n := by
    obtain ⟨_,hx,_⟩ := List.mem_map.mp h.2.1
    obtain ⟨_,_,_,hn,_⟩ := mem_divisions.mp hx
    exact hn
  rcases IMark.Long.Tracks.gate_cases h.2.1 with e|e
  · exact False.elim (h.2.2 (3*(n/2)) (by omega) (by omega) (triple (by omega) e.2))
  refine ⟨n/3,by omega,by omega,e.2,?_⟩
  intro m hm he hz
  exact h.2.2 (3*m) (by omega) (by omega) (triple (by omega) hz)

/-- Start whose last initial value lies at the final gate. -/
def anchor (v L : Nat) := 3*L+1-v

/-- The time at which all earlier zero histories have at most two futures. -/
def splitTime (u v L : Nat) := anchor v L + (width u-1)

/-- The first multiple of five at or after `splitTime`. -/
def marker (u L : Nat) := 3*L + (if u = 1 then 35 else 25)

theorem LastFive.times (g : Star u v) (h : LastFive u v L) :
    anchor v L + v = 3*L+1 ∧ 3*L ≤ splitTime u v L ∧
    splitTime u v L ≤ marker u L ∧ marker u L < splitTime u v L + 5 ∧
    5 ∣ marker u L := by
  have := h.lower g
  have := h.1
  unfold splitTime anchor marker width
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> omega

/-- The all-zero restart bypasses the last gate. It stays wrong at
every multiple of five, starting at that gate itself. -/
theorem LastFive.ray (g : Star u v) (h : LastFive u v L) (hm : 3*L ≤ m) (hd : 5 ∣ m) :
    guess u v (anchor v L) 0 m = 0 ∧ value u v m ≠ 0 := by
  have hb := (h.times g).1
  have hl := h.lower g
  have hg := g.pos
  have h5 : u+v = 5 := by unfold Star at g; omega
  have h₀ := (h.gate g).1
  refine ⟨?_,h.2.2 _ (by omega) hd⟩
  have hz : guess u v (anchor v L) 0 (3*L) = 0 := by rw [guess,ite_eq_right (by omega)]
  have he := IMark.Long.Tracks.propagate (k := (m-3*L)/5) hg.1 hg.2
    (guess_zero_legal g _).1 (by omega) hz (fun j hj _ => by
      rw [h5]
      exact (h.gate g).2.2 _ (by omega) (by omega))
  rwa [h5,show 3*L+(m-3*L)/5*5 = m by omega] at he

theorem LastFive.failure (g : Star u v) (h : LastFive u v L) (c : Nat) :
    ¬LocalBound u v (anchor v L) c := by
  intro H
  have := (h.times g).1
  have hl := h.1
  obtain ⟨hz,hn⟩ := h.ray g (m := 3*L+5*(c+1)) (by omega) (by omega)
  exact hn ((H _ _ (guess_zero_legal g _) (IMark.Long.Tracks.real_legal g.pos.1 g.pos.2 _)
    _ (by omega)).mp hz)

theorem LastFive.first (g : Star u v) (h : LastFive u v L) :
    ∃ a, Persistent u v a ∧ a ≤ anchor v L := by
  have ne : ¬Pointwise u v := by
    intro hs
    obtain ⟨c,hc⟩ := (pointwise_iff_local g).mp hs (anchor v L)
    exact h.failure g c hc
  obtain ⟨a,ha⟩ := (not_pointwise_iff g).mp ne
  refine ⟨a,ha,?_⟩
  by_cases e : anchor v L < a
  · obtain ⟨c,hc⟩ := (ha.threshold g _).mpr e
    exact False.elim (h.failure g c hc)
  omega

/-- The all-zero history at the first persistent start never catches up. -/
theorem Persistent.wrong (g : Star u v) (h : Persistent u v a) (t : Nat) :
    ¬ZeroTail (guess u v a 0) (value u v) t := by
  intro hc
  apply h.2 (t+width u)
  intro n hn
  have ht := nonzero_last g h.1 (probe_legal g (Nat.le_of_lt h.1.1) false).1
    (by rw [(probe_seed g false a).1]; decide) (by omega : a+(width u-1) ≤ n)
  exact (hc n (by omega)).trans ht.symm

/-- The same erroneous numerical history is legal at every subsequent
start, so there is no need to pick fresh initial values for each one. -/
theorem Persistent.witness (g : Star u v) (h : Persistent u v a) (hb : a ≤ b) :
    Legal u v b (guess u v a 0) ∧
    ∀ t, ¬ZeroTail (guess u v a 0) (value u v) t := by
  have hf := guess_zero_legal g a
  refine ⟨⟨fun m hm => hf.1 m (by omega),?_⟩,h.wrong g⟩
  intro m hm _
  by_cases hs : m < a+v
  · exact hf.2 m (by omega) hs
  have size (xs : List Nat) : mex xs ≤ xs.length := by
    have sub : List.range (mex xs) ⊆ xs := fun _ hi => mem_of_lt_mex (List.mem_range.mp hi)
    simpa using List.nodup_range.length_le_of_subset sub
  rw [hf.1 m (by omega)]
  apply Nat.le_trans (size _)
  have := g.pos
  simp [moves,IMark.moves,divValues,show 0 < u by omega,show 0 < v by omega,
    show u ≤ m by omega,show v ≤ m by omega]

private theorem zero_tail {p q : Nat → Nat} (h : Same (bit 0 p) (bit 0 q) n) :
    ZeroTail p q n := by
  intro i hi
  simpa only [bit,decide_eq_true_eq] using Bool.eq_iff_iff.mp (h i hi)

/-- Once a permanent split exists, its two representatives describe
the tails at *all* starts, with no restriction on the seed values. -/
theorem Persistent.classify (g : Star u v) (h : Persistent u v a) (hf : Follows u v b f) :
    ZeroTail f (value u v) (max a b + (width u-1)) ∨
    ZeroTail f (guess u v a 0) (max a b + (width u-1)) := by
  rcases two_low (j := 0) g (by decide) (max a b) _ _ _
      ((zero_tracks hf).restrict (Nat.le_max_right a b))
      ((zero_tracks (guess_zero_legal g a).1).restrict (Nat.le_max_left a b))
      (zero_tracks (real_follows g.pos.1 g.pos.2 (max a b))) with e|e|e
  · exact Or.inr (zero_tail e)
  · exact Or.inl (zero_tail e)
  · exact False.elim (h.wrong g _ (zero_tail e))

/-- All earlier histories already agree with truth at the time of
the sharp two-track reduction at the first persistent start. -/
theorem Persistent.before (g : Star u v) (h : Persistent u v a) (hb : b < a)
    (hf : Follows u v b f) : ZeroTail f (value u v) (a+(width u-1)) :=
  zero_tail ((h.1.agree g) _ _ ((zero_tracks hf).restrict (by omega))
    (zero_tracks (real_follows g.pos.1 g.pos.2 (a-1))))

theorem Persistent.le_anchor (g : Star u v) (h : Persistent u v a) (hl : LastFive u v L) :
    a ≤ anchor v L := by
  obtain ⟨_,hp,he⟩ := hl.first g
  rwa [h.unique g hp]

/-- The persistent representative is zero at every multiple of five
from the two-track reduction at the last gate onward. -/
theorem LastFive.canonical (g : Star u v) (h : LastFive u v L) (hp : Persistent u v a)
    (hm : splitTime u v L ≤ m) (hd : 5 ∣ m) :
    guess u v a 0 m = 0 ∧ value u v m ≠ 0 := by
  have he := hp.classify g (guess_zero_legal g (anchor v L)).1
  rw [Nat.max_eq_right (hp.le_anchor g h)] at he
  obtain ⟨hz,hn⟩ := h.ray g (Nat.le_trans (h.times g).2.1 hm) hd
  rcases he with e|e
  · exact False.elim (hn ((e m hm).mp hz))
  · exact ⟨(e m hm).mp hz,hn⟩

/-- At all restarts through the anchor, one common comparison
decides the entire zero tail from a possibly much earlier heap.
The same comparison works at any later multiple of five. -/
theorem LastFive.test (g : Star u v) (h : LastFive u v L) (hp : Persistent u v a)
    (hf : Follows u v b f) (hb : b ≤ anchor v L)
    (hm : splitTime u v L ≤ m) (hd : 5 ∣ m) :
    f m ≠ 0 ↔ ZeroTail f (value u v) (max a b + (width u-1)) := by
  have ha := hp.le_anchor g h
  have ht : max a b + (width u-1) ≤ m := by unfold splitTime at hm; omega
  obtain ⟨hz,hn⟩ := h.canonical g hp hm hd
  constructor
  · intro he
    rcases hp.classify g hf with e|e
    · exact e
    · exact False.elim (he ((e m ht).mpr hz))
  · exact fun he hz' => hn ((he m ht).mp hz')

/-- The first persistent start is the least start whose all-zero
history is zero at the common marker. -/
theorem LastFive.earliest (g : Star u v) (h : LastFive u v L) (hp : Persistent u v a) :
    guess u v a 0 (marker u L) = 0 ∧ ∀ b, b < a → guess u v b 0 (marker u L) ≠ 0 := by
  obtain ⟨_,_,ht,_,hd⟩ := h.times g
  obtain ⟨hz,hn⟩ := h.canonical g hp ht hd
  refine ⟨hz,?_⟩
  intro b hb hzero
  have := hp.le_anchor g h
  unfold splitTime at ht
  exact hn ((hp.before g hb (guess_zero_legal g b).1 _ (by omega)).mp hzero)

/-- A short reset starting at `n` forgets all binary histories. -/
def quick (u v n : Nat) :=
  resets u v (letters (gates u v) v n (width u))

/-- The last short reset plus one, scanning starts strictly below `n`.
The default is zero if the search range contains no reset. -/
def frontier (u v : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if quick u v n then n+1 else frontier u v n

/-- No assumption about multiples of five is needed to identify
the greatest short reset from a persistent start. -/
theorem Persistent.greatest (g : Star u v) (h : Persistent u v a) :
    quick u v (a-1) = true ∧ ∀ n, a ≤ n → quick u v n = false := by
  have ha := h.1.1
  constructor
  · exact (resets_iff g).mpr ((reset_iff g).mpr ((local_iff g (by omega)).mp h.1.2))
  intro n hn
  by_cases he : quick u v n = true
  · have e := (reset_iff g).mp ((resets_iff g).mp he)
    have hlt := (h.threshold g n).mp ⟨width u,(local_iff g (by omega)).mpr e⟩
    omega
  simpa using he

theorem Persistent.locate (g : Star u v) (h : Persistent u v a) (hn : a ≤ n) :
    frontier u v n = a := by
  obtain ⟨he,hgt⟩ := h.greatest g
  induction n with
  | zero => have := h.1.1; omega
  | succ n ih =>
    rw [frontier]
    by_cases h₀ : n < a
    · rw [show a-1 = n by omega] at he
      rw [ite_eq_left he]
      omega
    · rw [hgt n (by omega),ite_eq_right (by decide : ¬false = true)]
      exact ih (by omega)

/-- The last true center determines the first permanent split by a
finite scan of short words alone. -/
theorem LastFive.frontier (g : Star u v) (h : LastFive u v L) :
    Persistent u v (Sparse.frontier u v (anchor v L)) := by
  obtain ⟨a,hp,hb⟩ := h.first g
  rwa [hp.locate g hb]

/-- The test using *all* histories at one heap is monotone in `b`.
The equivalence even holds when `b` exceeds the marker, since initial
values before the start are unconstrained. -/
theorem LastFive.decision (g : Star u v) (h : LastFive u v L) (hp : Persistent u v a) :
    (∀ f, Legal u v b f → f (marker u L) ≠ 0) ↔ b < a := by
  obtain ⟨_,_,ht,_,hd⟩ := h.times g
  obtain ⟨hz,hn⟩ := h.canonical g hp ht hd
  have := hp.le_anchor g h
  unfold splitTime at ht
  constructor
  · intro he
    by_cases hlt : b < a
    · exact hlt
    exact False.elim (he _ (hp.witness g (by omega : a ≤ b)).1 hz)
  · exact fun hlt _ hf he => hn ((hp.before g hlt hf.1 _ (by omega)).mp he)

/-- Binary search in the range up to the anchor can use reset words
ending at one fixed absolute time. Later starts beyond `splitTime`
test the empty word, which correctly fails to reset. -/
theorem LastFive.reset_test (g : Star u v) (h : LastFive u v L) (hp : Persistent u v a) :
    resets u v (letters (gates u v) v b (splitTime u v L - b)) = true ↔ b < a := by
  have ha := hp.le_anchor g h
  have ht : a + (width u-1) ≤ splitTime u v L := by unfold splitTime; omega
  rw [resets_iff g,reset_iff g]
  constructor
  · intro he
    by_cases hlt : b < a
    · exact hlt
    have := hp.1.1
    exact (hp.threshold g b).mp ⟨_,(local_iff g (by omega)).mpr he⟩
  · intro hlt
    exact (hp.1.agree g).extend (by omega) (by omega)

/-- At the first permanent split, just the seed bits and the local
division gates suffice to predict the common marker exactly. -/
theorem LastFive.route (g : Star u v) (h : LastFive u v L) (hp : Persistent u v a)
    (hf : Follows u v a f) :
    f (marker u L) = 0 ↔ chooseZero u v a (bit 0 f) = true := by
  obtain ⟨_,_,ht,_,hd⟩ := h.times g
  obtain ⟨hz,hn⟩ := h.canonical g hp ht hd
  have := hp.le_anchor g h
  unfold splitTime at ht
  rw [outcome g hp.1 hf (by omega)]
  cases chooseZero u v a (bit 0 f) <;> simp [hz,hn]

end IMark.Long.Sparse
