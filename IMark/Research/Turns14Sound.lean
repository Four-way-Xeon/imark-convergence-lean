import IMark.Research.Turns14Check

/-!
# Meaning of the backward search

At position `n`, `row q n` is the four-bit history ending at `n`.
The corresponding division rows end at the floors of `n/2` and `n/3`.
The backward transition changes a division row precisely at a multiple
of its divisor.
-/

namespace IMark.Long.Rank.Turns14

open Check

abbrev gate := block 1 4 0
abbrev real := bit 0 (value 1 4)
theorem game : Star 1 4 := Or.inl ⟨rfl,rfl⟩

variable {a n m d k w r x y z t i j : Nat} {q : Nat → Bool}

theorem reference (a : Nat) : Tracks 1 4 a gate real :=
  zero_tracks (real_follows (by decide) (by decide) a)

def row (q : Nat → Bool) (n : Nat) := frame 1 q (n-3)

theorem row_lt (q : Nat → Bool) (n : Nat) : row q n < 16 :=
  frame_lt game q _

theorem row_last (hn : 3 ≤ n) : (row q n).testBit 0 = q n := by
  rw [row,frame_last game,show n-3+(4-1) = n by omega]

theorem row_step (hq : Tracks 1 4 a gate q) (hn : a+4 ≤ n) :
    row q n = step 1 4 (gate n) (row q (n-1)) := by
  rw [row,row,show n-3 = n-1-3+1 by omega,hq.slide game (by omega),
    show n-1-3+4 = n by omega]

def incoming (d n : Nat) := decide (n%d = 0) && real (n/d)

theorem gate_eq (hn : 0 < n) : gate n = (incoming 2 n || incoming 3 n) := by
  apply Bool.eq_iff_iff.mpr
  rw [gate,block,decide_eq_true_eq]
  simp only [incoming,real,bit,divValues,List.mem_map,mem_divisions,
    List.mem_cons,List.not_mem_nil,or_false,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro (lt | ⟨q,⟨d,hd,_,_,hdv,hq⟩,hv⟩)
    · omega
    subst q
    rcases hd with rfl|rfl <;> omega
  · rintro (⟨h,h'⟩|⟨h,h'⟩)
    · exact .inr ⟨_,⟨2,.inl rfl,by omega,hn,by omega,rfl⟩,h'⟩
    · exact .inr ⟨_,⟨3,.inr rfl,by omega,hn,by omega,rfl⟩,h'⟩

private theorem before_mem (hd : d = 2 ∨ d = 3) (hn : 12 ≤ n)
    (hr : r%36 = n%36) (hm : n%d = 0)
    (hy : y.testBit (row real (n/d)) = true) :
    (before d r y (real (n/d))).testBit (row real ((n-1)/d)) = true := by
  have hlo : 4 ≤ n/d := by rcases hd with rfl|rfl <;> omega
  have he : (n-1)/d = n/d-1 := by rcases hd with rfl|rfl <;> omega
  have h : (pull (gate (n/d)) (y &&& pick (real (n/d)))).testBit
      (row real ((n-1)/d)) = true := by
    rw [he,pull_bit (row_lt _ _),← row_step (reference 0) (by omega : 0+4 ≤ n/d),
      Nat.testBit_and,hy,Bool.true_and]
    exact (pick_bit (row_lt _ _) _).mpr (row_last (by omega))
  have allow : gate (n/d) = true → r%(2*d) = 0 ∨ r%(3*d) = 0 := by
    rw [gate_eq (by omega)]
    simp only [incoming,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    rcases hd with rfl|rfl <;> omega
  unfold before
  dsimp only
  split
  · rw [Nat.testBit_or,Bool.or_eq_true]
    cases e : gate (n/d) <;> rw [e] at h
    · exact .inl h
    · exact .inr h
  · rename_i no
    rwa [show gate (n/d) = false from Bool.eq_false_iff.mpr (fun hh => no (allow hh))] at h

private theorem parent_mem (hd : d = 2 ∨ d = 3) (hn : 12 ≤ n)
    (hr : r%36 = n%36) (hy : y.testBit (row real (n/d)) = true) :
    ∃ e ∈ parent d r y, e.1 = incoming d n ∧
      e.2.testBit (row real ((n-1)/d)) = true := by
  have he : r%d = n%d := by rcases hd with rfl|rfl <;> omega
  rw [parent,he]
  split
  · rename_i hm
    have h := before_mem hd hn hr hm hy
    rw [incoming,decide_eq_true hm,Bool.true_and]
    cases e : real (n/d) <;> rw [e] at h
    · exact ⟨_,List.mem_cons_self,rfl,h⟩
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,h⟩
  · rename_i hm
    have e : (n-1)/d = n/d := by rcases hd with rfl|rfl <;> omega
    exact ⟨_,List.mem_cons_self,by simp [incoming,hm],by simpa [e] using hy⟩

/-- A short word carries a true final seed bit to the target for *all*
choices of the other three seed bits. -/
def Forces (s t : Nat) := ∀ p, Tracks 1 4 (s-3) gate p → p s = true → p t = true

private def Pulls (t n x : Nat) :=
  ∀ p, Tracks 1 4 (n-3) gate p → p t = false → x.testBit (row p n) = true

private theorem Pulls.prev (h : Pulls t n x) (hn : 4 ≤ n) :
    Pulls t (n-1) (pull (gate n) x) := by
  intro p hp hf
  rw [pull_bit (row_lt _ _),← row_step hp (by omega)]
  exact h p (fun i hi => hp i (by omega)) hf

private theorem nonempty (h : x.testBit i = true) : x ≠ 0 := by
  rintro rfl
  simp at h

private theorem keep_or_force (hn : 3 ≤ n) (h : Pulls t n x)
    (hj : j.testBit (row q n) = true) :
    (q n = true ∧ Forces n t) ∨ (keep x j).testBit (row q n) = true := by
  unfold keep
  split
  · rename_i he
    cases e : q n with
    | false =>
      right
      rw [Nat.testBit_and,hj,Bool.true_and]
      exact (pick_bit (row_lt _ _) _).mpr ((row_last hn).trans e)
    | true =>
      refine .inl ⟨rfl,?_⟩
      intro p hp hx
      cases ht : p t with
      | true => rfl
      | false =>
        have he' : (x &&& pick true).testBit (row p n) = true := by
          rw [Nat.testBit_and,h p hp ht,Bool.true_and]
          exact (pick_bit (row_lt _ _) _).mpr ((row_last hn).trans hx)
        exact False.elim (nonempty he' he)
  exact .inr hj

private theorem sound (hq : Tracks 1 4 a gate q) (hf : real t = false)
    (hn : 12+k ≤ n) (ha : a+3+k ≤ n) (ht : n ≤ t)
    (hr : r%36 = n%36) (hk : k ≤ r)
    (hx : Pulls t n x) (hj : j.testBit (row q n) = true)
    (hy : y.testBit (row real (n/2)) = true)
    (hz : z.testBit (row real (n/3)) = true)
    (checked : check k w r x j y z = true) :
    ∃ s, n ≤ s+w ∧ s < n ∧ q s = true ∧ Forces s t := by
  induction k generalizing n w r x j y z with
  | zero =>
    have e := nonempty (hx _ (reference _) hf)
    simp [check,done,e,nonempty hj,nonempty hy,nonempty hz] at checked
  | succ k ih =>
    have e := nonempty (hx _ (reference _) hf)
    have hn' : 12 ≤ n := by omega
    obtain ⟨b,hb,hb',hy'⟩ := parent_mem (Or.inl rfl) hn' hr hy
    obtain ⟨c,hc,hc',hz'⟩ := parent_mem (Or.inr rfl) hn' hr hz
    simp only [check,done,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at checked
    have he := checked.resolve_left (by simp [e,nonempty hj,nonempty hy,nonempty hz])
    have test := he b hb c hc
    rw [hb',hc',← gate_eq (by omega)] at test
    have hx' := hx.prev (by omega)
    have hj' : (pull (gate n) j).testBit (row q (n-1)) = true := by
      rw [pull_bit (row_lt _ _),← row_step hq (by omega)]
      exact hj
    by_cases hw : w = 0
    · rw [ite_eq_left hw] at test
      obtain ⟨s,hs,ht',hq',hforce⟩ := ih (n := n-1) (r := r-1) (w := w-1)
        (by omega) (by omega) (by omega) (by omega) (by omega)
        hx' hj' hy' hz' test
      omega
    rw [ite_eq_right hw] at test
    rcases keep_or_force (by omega : 3 ≤ n-1) hx' hj' with h | h
    · exact ⟨n-1,by omega,by omega,h⟩
    obtain ⟨s,hs,ht',hq',hforce⟩ := ih (n := n-1) (r := r-1) (w := w-1)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      hx' h hy' hz' test
    exact ⟨s,by omega,by omega,hq',hforce⟩

theorem nearby (hq : Tracks 1 4 a gate q) (ht : 69 ≤ t) (ha : a+60 ≤ t)
    (hj : q t = true) (hf : real t = false) :
    ∃ s, t ≤ s+reach (t%36) ∧ s < t ∧ q s = true ∧ Forces s t := by
  have full (m : Nat) : (0xFFFF : Nat).testBit (row real m) = true := by
    rw [show (0xFFFF : Nat) = 2^16-1 by decide,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true (row_lt _ _)
  refine sound hq hf (k := 57) (by omega) (by omega) (Nat.le_refl t) (r := 72+t%36)
    (by omega) (by omega) (x := pick false) (j := pick true) ?_ ?_ (full _) (full _)
    (exhaustive ⟨t%36,by omega⟩)
  · intro p _ h
    exact (pick_bit (row_lt _ _) _).mpr ((row_last (by omega)).trans h)
  exact (pick_bit (row_lt _ _) _).mpr ((row_last (by omega)).trans hj)

theorem predecessor (hq : Tracks 1 4 a gate q) (ht : 69 ≤ t) (ha : a+60 ≤ t)
    (hj : q t = true) (hf : real t = false) :
    ∃ s, t ≤ s+57 ∧ s < t ∧ q s = true ∧ Forces s t := by
  obtain ⟨s,hs,h⟩ := nearby hq ht ha hj hf
  unfold reach at hs
  refine ⟨s,?_,h⟩
  split at hs
  · omega
  split at hs <;> omega

end IMark.Long.Rank.Turns14
