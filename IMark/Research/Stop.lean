import IMark.Research.FiveTest
import IMark.Research.RankLiftRange
import IMark.Research.RankLiftBand
import IMark.Research.Transfer14PhaseFinite

/-!
# A finite test for permanent zero discrepancies

For a fixed start and a fixed initial history, at a sufficiently late
multiple of five a single comparison with the true outcome is decisive.
The bound is explicit and does not assume pointwise convergence.
-/

namespace IMark.Long.Stars

open Rank

variable {u v a b i k L m n t : Nat} {f : Nat → Nat}

/-- How far away each row's local phase rules start to apply. -/
def origin (u a : Nat) := (if u = 1 then 1296 else 36) * (a+100)

/-- A run of unresolved windows forces the permanent absence of
multiples of five among true zero positions. -/
def Guard (u v a L : Nat) : Prop :=
  ∀ f, Follows u v a f →
    (∀ m, a ≤ m → m ≤ horizon u L+92 →
      ∃ i, i < v ∧ bit 0 (value u v) (m+i) ≠ bit 0 f (m+i)) →
    ∀ n, L ≤ n → 5 ∣ n → value u v n ≠ 0

set_option maxRecDepth 4000 in
theorem guard_of_band (g : Star u v)
    (h : ∀ f, Follows u v a f →
      (∀ m, a ≤ m → m ≤ horizon u L + 92 →
        ∃ i, i < v ∧ bit 0 (value u v) (m+i) ≠ bit 0 f (m+i)) →
      ∀ n, L ≤ n → n ≤ horizon u L → 5 ∣ n → value u v n ≠ 0) : Guard u v a L := by
  intro f hf hs n hn hd hz
  have hit := (five_iff g L).mpr ⟨n,hn,hd,hz⟩
  simp only [five, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hit
  obtain ⟨j,hj,hj',e⟩ := hit
  exact h f hf hs (L+j) (by omega) (by omega) (by omega) e

set_option maxRecDepth 4000 in
theorem guard (g : Star u v) (a : Nat) : Guard u v a (Phase.beginAt (origin u a)) := by
  apply guard_of_band g
  intro f hf hs n hn hi hd
  rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have rules := Phase14.local_band_short
      (M := horizon 1 (Phase.beginAt (origin 1 a))+40) hf
      (fun m hm ht => hs m hm (by omega))
    exact rules.no_five (Or.inr ⟨rfl,rfl,rfl⟩)
      (fun _ h => of_decide_eq_true h.1) _ hn (by omega) hd
  · have rules := Lift.band52 (M := horizon 2 (Phase.beginAt (origin 2 a))+40) hf
      (fun m hm ht => hs m hm (by omega))
    exact rules.no_five (Or.inl ⟨rfl,rfl,rfl⟩)
      (fun _ h => of_decide_eq_true h.1) _ hn (by omega) hd

private theorem unresolved (g : Star u v) (hf : Follows u v a f)
    (hm : a ≤ m) (hn : m ≤ n) (h : bit 0 f n ≠ bit 0 (value u v) n) :
    ∃ i, i < v ∧ bit 0 (value u v) (m+i) ≠ bit 0 f (m+i) := by
  apply Classical.byContradiction
  intro bad
  have eq (i : Nat) (hi : i < v) : bit 0 (value u v) (m+i) = bit 0 f (m+i) :=
    Classical.byContradiction (fun he => bad ⟨i,hi,he⟩)
  have e : frame u (bit 0 f) m = frame u (bit 0 (value u v)) m := by
    have h₀ := eq 0 (by have := g.pos; omega)
    rw [Nat.add_zero] at h₀
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · unfold frame
      rw [h₀, eq 1 (by decide), eq 2 (by decide), eq 3 (by decide)]
    · simp only [frame, Nat.reduceEqDiff, ↓reduceIte]
      rw [h₀, eq 1 (by decide), eq 2 (by decide)]
  exact h (same_of_frame g (zero_tracks hf) (zero_tracks (real_follows g.pos.1 g.pos.2 a))
    hm (Nat.le_refl _) e n hn)

/-- The first term allows a complete phase test. The second gives a
later position at which the two possible continuations can be identified. -/
def time (u a L : Nat) := max (horizon u L+92) (5*(L+a+1)+36)

/-- A single late error forces a disagreement at every sufficiently
late multiple of five for the *same* play. -/
theorem persistent (g : Star u v) (hL : Guard u v a L) (hf : Follows u v a f)
    (hn : time u a L ≤ n) (he : bit 0 f n ≠ bit 0 (value u v) n) :
    ∀ m, time u a L ≤ m → 5 ∣ m → f m = 0 ∧ value u v m ≠ 0 := by
  have hg := g.pos
  have h5 : u+v = 5 ∧ v ≤ 4 ∧ width u ≤ 36 := by
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have no := hL f hf (fun i hi ht => unresolved g hf hi (by unfold time at hn; omega) he)
  let x := 5*(L+a+1)
  let b := x+1-v
  have hx : 5 ∣ x ∧ 5*L ≤ x ∧ a+5 ≤ x := by unfold x; omega
  have hb : a ≤ b ∧ b+v = x+1 := by unfold b; omega
  have ht : x+36 ≤ time u a L := Nat.le_max_right _ _
  let q := guess u v b 0
  have hq : Follows u v b q := (guess_zero_legal g b).1
  have active (m) (hm : time u a L ≤ m) (hd : 5 ∣ m) :
      q m = 0 ∧ value u v m ≠ 0 := by
    have hi : q x = 0 := by unfold q; rw [guess, ite_eq_right (by omega)]
    have hfree (k : Nat) : 0 ∉ divValues u v (x+k*(u+v)) := by
      rw [h5.1]
      intro hit
      rcases IMark.Long.Tracks.gate_cases hit with h|h <;>
        exact no _ (by omega) (by omega) h.2
    refine ⟨?_, no _ (by omega) hd⟩
    have hz := IMark.Long.Tracks.propagate (k := (m-x)/5) hg.1 hg.2 hq
      (by omega) hi (fun j _ _ => hfree j)
    rwa [h5.1, show x+(m-x)/5*5 = m by omega] at hz
  intro m hm hd
  obtain ⟨h₀,h₁⟩ := active m hm hd
  have htr := zero_tracks (real_follows hg.1 hg.2 b)
  rcases two_low (j := 0) g (by decide) b _ _ _
      ((zero_tracks hf).restrict hb.1) htr (zero_tracks hq) with e|e|e
  · exact False.elim (he (e n (by omega)))
  · have h := Bool.eq_iff_iff.mp (e m (by omega))
    simp only [bit, decide_eq_true_eq] at h
    exact ⟨h.mpr h₀,h₁⟩
  · have h := Bool.eq_iff_iff.mp (e m (by omega))
    simp only [bit, decide_eq_true_eq] at h
    exact False.elim (h₁ (h.mpr h₀))

/-- An individual zero-bit trajectory eventually agrees with truth. -/
def Settles (u v : Nat) (f : Nat → Nat) : Prop :=
  ∃ t, ∀ n, t ≤ n → (f n = 0 ↔ value u v n = 0)

theorem settles_iff_tail (g : Star u v) (hL : Guard u v a L) (hf : Follows u v a f) :
    Settles u v f ↔ ∀ n, time u a L ≤ n → (f n = 0 ↔ value u v n = 0) := by
  constructor
  · rintro ⟨t,ht⟩ n hn
    have he : bit 0 f n = bit 0 (value u v) n := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨hz, hne⟩ := persistent g hL hf hn bad (5*(t+n)) (by omega) (by omega)
      exact hne ((ht _ (by omega)).mp hz)
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp he
  · exact fun h => ⟨_,h⟩

/-- A *single* comparison at any sufficiently late multiple of five
detects whether this initial history will ever settle in outcome. -/
theorem single_test (g : Star u v) (hL : Guard u v a L) (hf : Follows u v a f)
    (hm : time u a L ≤ m) (hd : 5 ∣ m) :
    Settles u v f ↔ (f m = 0 ↔ value u v m = 0) := by
  rw [settles_iff_tail g hL hf]
  refine ⟨fun h => h m hm, ?_⟩
  intro he n hn
  have eq : bit 0 f n = bit 0 (value u v) n := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨hz, hne⟩ := persistent g hL hf hn bad _ hm hd
    exact hne (he.mp hz)
  simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp eq

/-- The theorem is effective even before improving the arithmetic cutoff.
Its worst-case size can be prohibitively large. -/
def cutoff (u a : Nat) := time u a (Phase.beginAt (origin u a))

def sample (u a : Nat) := 5*((cutoff u a+4)/5)

theorem settles_iff_sample (g : Star u v) (hf : Follows u v a f) :
    Settles u v f ↔ (f (sample u a) = 0 ↔ value u v (sample u a) = 0) := by
  apply single_test g (guard g a) hf
  · change cutoff u a ≤ sample u a
    unfold sample
    omega
  · unfold sample; omega

/-- At one start, all legal seeds can be tested by just the same finite time. -/
theorem local_cutoff (g : Star u v) (hL : Guard u v a L) :
    (∃ c, Sparse.LocalBound u v a c) ↔ Sparse.LocalBound u v a (time u a L-a) := by
  constructor
  · rintro ⟨c,hc⟩ f q hf hq n hn
    have eq (p) (hp : Legal u v a p) : p n = 0 ↔ value u v n = 0 :=
      (settles_iff_tail g hL hp.1).mp
        ⟨_,hc _ _ hp (IMark.Long.Tracks.real_legal g.pos.1 g.pos.2 a)⟩ n (by omega)
    exact (eq f hf).trans (eq q hq).symm
  · exact fun h => ⟨_,h⟩

/-- At starts with all binary histories legal, this only reads a finite
word of true division blockers. -/
theorem local_reset (g : Star u v) (ha : v ≤ a) (hL : Guard u v a L) :
    (∃ c, Sparse.LocalBound u v a c) ↔
      resets u v (letters (block u v 0) v a (time u a L-a)) = true := by
  rw [local_cutoff g hL, Sparse.local_iff g ha, resets_iff g, reset_iff g]

private theorem time_ge (u a L : Nat) : a ≤ time u a L := by unfold time; omega

/-- Having no failed five-test yields an explicit bound depending on
the start for the *full* guess, even on illegal seeds. -/
theorem full_time (g : Star u v) (h : Pointwise u v)
    (ha : v ≤ a) (hL : Guard u v a L)
    (hb : time u a L+555 ≤ b) (hK : Guard u v b k)
    (hf : Follows u v a f) (hm : time u b k+675 ≤ m) : f m = value u v m := by
  have agree {t r} (ht : v ≤ t) (hr : Guard u v t r) :
      Agree u v (block u v 0) t (time u t r) := by
    have e := (local_cutoff g hr).mp ((Sparse.pointwise_iff_local g).mp h t)
    have hh := (Sparse.local_iff g ht).mp e
    rw [Nat.add_sub_cancel' (time_ge _ _ _)] at hh
    exact hh
  exact two_resets g (agree ha hL) (time_ge _ _ _) (agree
    (by have := time_ge u a L; omega : v ≤ b) hK) hb (time_ge _ _ _) hf hm

end IMark.Long.Stars
