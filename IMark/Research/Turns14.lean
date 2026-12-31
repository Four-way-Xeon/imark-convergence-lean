import IMark.Research.Turns14Sound
import IMark.Research.Transfer14Delay
import IMark.Research.ResetWord

/-!
# One-bit propagation for subtractions 1 and 4

An edge is determined by at most 57 consecutive zero blockers. It
tests the eight possible histories with a true last bit. The backward
search proves that these one-bit implications suffice to trace every
late extra true bit back to a bounded neighborhood of its seed.
-/

namespace IMark.Long.Rank.Turns14

variable {a c b k s t m n : Nat} {q : Nat → Bool}

def permits (s t : Nat) :=
  (List.range 16).all fun i =>
    !(i.testBit 0) || (feed 1 4 i (letters gate 4 (s-3) (t-s))).testBit 0

private theorem feed_end (hs : 3 ≤ s) (ht : s ≤ t)
    (hq : Tracks 1 4 (s-3) gate q) :
    (feed 1 4 (row q s) (letters gate 4 (s-3) (t-s))).testBit 0 = q t := by
  rw [row,feed_letters game hq,frame_last game,show s-3+(t-s)+(4-1) = t by omega]

theorem permits_iff (hs : 3 ≤ s) (ht : s ≤ t) :
    permits s t = true ↔ Forces s t := by
  simp only [permits,List.all_eq_true,List.mem_range,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · intro h p hp he
    have hh := h _ (row_lt p s)
    rw [row_last hs,he,feed_end hs ht hp] at hh
    simpa using hh
  · intro h i hi
    have hp := fromBits_tracks game gate (s-3) i
    have he : row (fromBits 1 4 (s-3) gate i) s = i := fromBits_frame game hi
    have hx := feed_end hs ht hp
    rw [he] at hx
    rw [hx]
    cases e : i.testBit 0 with
    | false => exact .inl rfl
    | true =>
      right
      apply h _ hp
      rw [← row_last (q := fromBits 1 4 (s-3) gate i) hs,he,e]

def Edge (s t : Nat) := s < t ∧ t ≤ s+57 ∧ permits s t = true

inductive Path (s : Nat) : Nat → Prop
  | start : Path s s
  | next {m n : Nat} : Path s m → Edge m n → Path s n

theorem Path.le (h : Path s t) : s ≤ t := by
  induction h with
  | start => omega
  | next _ e ih => have := e.1; omega

theorem Path.transmit (h : Path s t) (hs : 3 ≤ s) (hq : Tracks 1 4 (s-3) gate q)
    (hx : q s = true) : q t = true := by
  induction h with
  | start => exact hx
  | next path e ih =>
    have := path.le
    exact (permits_iff (by omega) (Nat.le_of_lt e.1)).mp e.2.2 _ (hq.restrict (by omega)) ih

theorem ancestry (hq : Tracks 1 4 a gate q) (ha : a+3 ≤ t)
    (hx : q t = true) (hy : real t = false) :
    ∃ s, a+3 ≤ s ∧ s ≤ a+68 ∧ Path s t := by
  induction t using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : n ≤ a+68
    · exact ⟨n,ha,e,.start⟩
    obtain ⟨m,hl,hr,he,f⟩ := predecessor hq (by omega) (by omega) hx hy
    have fm : real m = false := by
      apply Bool.eq_false_iff.mpr
      intro hb
      have hh := f _ (reference _) hb
      rw [hy] at hh
      contradiction
    obtain ⟨s,hs,hb,path⟩ := ih m hr (by omega) he fm
    exact ⟨s,hs,hb,.next path ⟨hr,hl,(permits_iff (by omega) (by omega)).mpr f⟩⟩

def Cap (c : Nat) := ∀ s t, 3 ≤ s → Path s t → real t = false → t+4 ≤ s+c

theorem cap_of_sync (h : Sync 1 4 c gate) : Cap c := by
  intro s t hs path ht
  let q := play 1 4 (s-3) gate true
  have hq : Tracks 1 4 (s-3) gate q := play_tracks game _ _ _
  have hx := path.transmit hs hq (by unfold q; rw [play,ite_eq_right (by omega)])
  by_cases hl : s-3+c ≤ t
  · rw [h _ _ _ hq (reference _) _ hl,ht] at hx
    contradiction
  omega

theorem sync_of_cap (h : Cap c) : Sync 1 4 (c+69) gate := by
  have correct (a : Nat) (q : Nat → Bool) (hq : Tracks 1 4 a gate q)
      (n : Nat) (hn : a+(c+69) ≤ n) : q n = real n := by
    have sub (m : Nat) (hm : a+c+65 ≤ m) (hx : q m = true) : real m = true := by
      cases e : real m with
      | true => rfl
      | false =>
        obtain ⟨s,h₁,h₂,path⟩ := ancestry hq (by omega) hx e
        have := h s m (by omega) path e
        omega
    apply Bool.eq_iff_iff.mpr
    refine ⟨sub n (by omega),?_⟩
    intro he
    rw [reference 0 n (by omega)] at he
    rw [hq n (by omega)]
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at he ⊢
    refine ⟨⟨he.1.1,?_⟩,?_⟩
    · apply Bool.eq_false_iff.mpr
      intro hx
      have e := sub (n-1) (by omega) hx
      rw [he.1.2] at e
      contradiction
    · apply Bool.eq_false_iff.mpr
      intro hx
      have e := sub (n-4) (by omega) hx
      rw [he.2] at e
      contradiction
  intro a p q hp hq t ht
  exact (correct a p hp t ht).trans (correct a q hq t ht).symm

theorem cap_of_bound (h : PaperBound 1 4 c) : Cap c :=
  cap_of_sync (zero_of_bound game h)

theorem bound_of_cap (h : Cap c) : PaperBound 1 4 (c+562) := by
  rw [show c+562 = c+69+493 by omega]
  exact bound_of_zero14_tight (sync_of_cap h)

theorem no_bound_iff_paths :
    (¬ ∃ c, PaperBound 1 4 c) ↔
      ∀ k, ∃ s t, 3 ≤ s ∧ s+k ≤ t ∧ Path s t ∧ value 1 4 t ≠ 0 := by
  constructor
  · intro h k
    apply Classical.byContradiction
    intro ne
    apply h
    refine ⟨_,bound_of_cap (c := k+4) ?_⟩
    intro s t hs path ht
    have hl : ¬s+k ≤ t := fun he => ne ⟨s,t,hs,he,path,by simpa [real,bit] using ht⟩
    omega
  · rintro h ⟨c,hc⟩
    obtain ⟨s,t,hs,hl,path,ht⟩ := h c
    have := cap_of_bound hc s t hs path (by simp [real,bit,ht])
    omega

end IMark.Long.Rank.Turns14
