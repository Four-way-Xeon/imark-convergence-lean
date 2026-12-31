import IMark.Research.ResetWord

/-!
# Two coupled Boolean rows with regularly spaced blocking opportunities

A lower row follows the Boolean recurrence and can be blocked only in
one residue class modulo `d`. Its bits are read as the upper blocking
letters, spaced `d` positions apart. For both step-five games and
`d = 2, 3`, two upper traces can be kept distinct forever.

A state contains the phase, lower window, and two upper windows.
The tables are finite inductive invariants checked in the kernel.
-/

namespace IMark.Long.Rank.SingleTrack

variable {u v d k t a b c j m : Nat} {U L z p q : Nat → Bool}

private abbrev State := Nat × Nat × Nat × Nat

private def table : Nat → Nat → List State
  | 1, 2 =>
    [(0,0,5,10), (1,0,4,9), (1,1,4,9), (0,1,0,5), (0,2,2,5), (1,2,2,4),
     (1,4,10,4), (1,5,9,4), (0,5,9,0), (0,9,9,0), (0,10,5,2), (1,10,5,2),
     (1,2,5,2), (1,4,4,10), (0,4,4,10), (0,5,4,9), (0,9,0,9), (1,8,2,9),
     (1,9,0,9), (1,10,2,5), (1,2,2,5), (0,0,10,5), (0,4,10,4), (0,5,9,4),
     (1,0,9,4), (1,1,9,4), (1,8,9,2), (1,9,9,0), (0,1,5,0), (0,2,5,2),
     (1,2,4,2), (1,5,4,9), (0,5,0,9), (0,10,2,5), (0,3,0,1), (1,6,2,5),
     (0,13,9,4), (0,6,4,8), (1,12,2,1), (1,13,0,1), (0,8,10,5), (0,7,0,1),
     (1,14,2,5), (0,12,10,4), (0,11,0,1), (0,14,0,8), (0,15,0,1), (1,3,5,14),
     (1,7,12,14), (1,11,5,14), (1,15,12,14)]
  | 1, 3 =>
    [(0,0,4,8), (1,0,5,2), (1,1,1,2), (2,1,9,2), (2,2,10,4), (0,2,10,4),
     (0,5,2,1), (1,4,2,5), (1,5,2,1), (1,10,4,10), (2,9,2,9), (2,10,4,10),
     (2,4,5,2), (0,2,4,10), (0,4,5,2), (0,9,9,2), (1,4,5,2), (1,5,1,2),
     (1,8,9,4), (1,9,9,2), (1,2,10,4), (2,9,9,2), (2,10,10,4), (2,0,10,5),
     (2,5,2,1), (0,4,2,5), (0,1,2,9), (0,10,4,10), (1,8,4,9), (1,9,2,9),
     (1,2,4,10), (2,0,5,10), (2,2,4,10), (2,5,1,2), (0,1,9,2), (0,5,1,2),
     (0,10,10,4), (1,10,10,4), (2,4,2,5), (0,9,2,9), (0,3,0,1), (1,6,5,10),
     (2,13,9,2), (0,6,2,5), (1,12,4,9), (1,13,2,9), (2,8,5,10), (0,0,9,2),
     (1,0,10,4), (1,1,10,2), (2,1,2,1), (2,2,2,4), (0,7,1,4), (1,14,10,5),
     (2,12,2,9), (0,8,4,10), (0,11,0,1), (0,12,2,5), (0,13,1,2), (0,14,2,5),
     (0,15,1,4), (1,3,2,3), (2,6,4,10), (1,7,1,2), (2,14,10,4), (1,11,2,3),
     (1,15,1,2), (2,3,0,8), (0,6,5,2), (1,12,9,4), (1,13,9,2), (2,8,10,5),
     (0,0,2,9), (1,0,4,10), (1,1,2,10), (2,1,1,2), (2,2,4,2), (2,7,0,8),
     (0,14,5,2), (2,11,0,8), (2,15,0,8)]
  | 2, 2 =>
    [(0,0,0,3), (1,0,3,4), (1,1,1,4), (0,1,4,1), (0,3,4,1), (1,2,1,6),
     (1,3,1,4), (1,6,1,6), (0,4,6,0), (0,6,6,1), (1,0,0,3), (1,4,0,6),
     (0,1,1,4), (0,0,3,0), (1,2,6,1), (1,3,4,1), (1,0,4,3), (1,1,4,1),
     (0,4,0,6), (0,6,1,6), (0,3,1,4), (1,0,3,0), (1,4,6,0), (1,6,6,1),
     (0,2,1,2), (0,5,1,4), (0,7,1,4), (1,5,1,4), (0,2,6,1), (1,7,1,4)]
  | 2, 3 =>
    [(0,0,1,4), (1,0,4,3), (1,1,0,3), (2,1,3,0), (2,3,3,0), (0,3,0,3),
     (0,6,0,6), (1,6,6,0), (1,4,6,1), (2,4,1,6), (2,0,1,4), (0,0,4,1),
     (0,1,0,3), (1,0,3,4), (1,1,3,0), (1,2,6,0), (1,3,3,0), (2,1,0,3),
     (2,3,0,3), (2,6,0,6), (0,3,3,0), (0,6,6,0), (0,4,6,1), (1,6,0,6),
     (1,4,1,6), (1,0,1,4), (2,4,6,1), (2,0,4,1), (0,1,3,0), (1,2,0,6),
     (1,3,0,3), (2,6,6,0), (0,4,1,6), (1,0,4,1), (0,2,0,2), (0,5,0,3),
     (0,7,0,3), (1,5,0,3), (2,2,6,0), (1,7,0,3), (2,5,0,3), (0,2,6,0),
     (2,7,0,3)]
  | _, _ => []

private def burst (u v d : Nat) (b : Bool) (x : Nat) : Nat :=
  let y := step u v false (step u v b x)
  if d = 2 then y else step u v false y

private def next (u v d : Nat) (b : Bool) (s : State) : State :=
  let lower := step u v b s.2.1
  ((s.1+1)%d, lower, burst u v d (lower.testBit 0) s.2.2.1,
    burst u v d (lower.testBit 0) s.2.2.2)

private def verify (u v d : Nat) : Bool :=
  let states := table u d
  ((List.range d).all fun r => (List.range (2^v)).all fun w =>
    states.any fun s => s.1 == r && s.2.1 == w &&
      decide (s.2.2.1 < 2^v) && decide (s.2.2.2 < 2^v)) &&
  states.all fun s =>
    s.2.2.1 != s.2.2.2 && states.contains (next u v d false s) &&
      (s.1 != 0 || states.contains (next u v d true s))

private theorem verified (g : Star u v) (hd : d = 2 ∨ d = 3) : verify u v d = true := by
  rcases g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hd with rfl | rfl <;> decide +kernel

private theorem initial (g : Star u v) (hd : d = 2 ∨ d = 3)
    {r w : Nat} (hr : r < d) (hw : w < 2^v) :
    ∃ x y, x < 2^v ∧ y < 2^v ∧ (r,w,x,y) ∈ table u d := by
  have h := verified g hd
  simp only [verify, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.any_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨t,l,x,y⟩, hs, ⟨⟨rfl,rfl⟩,hx⟩,hy⟩ := h.1 r hr w hw
  exact ⟨x, y, hx, hy, hs⟩

private theorem invariant (g : Star u v) (hd : d = 2 ∨ d = 3)
    {s : State} (hs : s ∈ table u d) :
    s.2.2.1 ≠ s.2.2.2 ∧ ∀ b : Bool, (b = true → s.1 = 0) → next u v d b s ∈ table u d := by
  have h := verified g hd
  simp only [verify, Bool.and_eq_true, List.all_eq_true, bne_iff_ne,
    List.contains_iff_mem, Bool.or_eq_true_iff] at h
  obtain ⟨⟨hne, hf⟩, ht⟩ := h.2 s hs
  refine ⟨hne, ?_⟩
  intro b hb
  cases b with
  | false => exact hf
  | true => exact ht.resolve_left (fun hn => hn (hb rfl))

private theorem jump (g : Star u v) (hd : d = 2 ∨ d = 3)
    (hu : ∀ m, U (d*m) = z m) (hf : ∀ m, ¬ d ∣ m → U m = false)
    (hp : Tracks u v a U p) (hb : a ≤ b) (he : b+v = d*m) :
    frame u p (b+d) = burst u v d (z m) (frame u p b) := by
  rcases hd with rfl | rfl
  · rw [hp.slide g (b := b+1) (by omega), hp.slide g hb, he,
      hu, hf _ (by omega)]
    rfl
  · rw [hp.slide g (b := b+2) (by omega), hp.slide g (b := b+1) (by omega),
      hp.slide g hb, he, hu, hf _ (by omega), hf _ (by omega)]
    rfl

/-- No synchronization bound is possible for the upper row. The
starting phase of the lower blocking opportunities is arbitrary. -/
theorem no_sync (g : Star u v) (hd : d = 2 ∨ d = 3)
    (hl : Tracks u v 0 L z) (hmask : ∀ m, L m = true → (m+k)%d = 0)
    (hu : ∀ m, U (d*m) = z m) (hf : ∀ m, ¬ d ∣ m → U m = false)
    (c : Nat) : ¬ Sync u v c U := by
  intro hs
  have hdpos : 0 < d := by omega
  let a := d*v-v
  have ha : a+v = d*v := by unfold a; rcases hd with rfl | rfl <;> omega
  let phase := fun j => (j+v+k)%d
  obtain ⟨x, y, hx, hy, ht⟩ := initial g hd
    (show phase 0 < d from Nat.mod_lt _ hdpos) (frame_lt g z 0)
  let p := fromBits u v a U x
  let q := fromBits u v a U y
  have hp : Tracks u v a U p := fromBits_tracks g _ _ _
  have hq : Tracks u v a U q := fromBits_tracks g _ _ _
  have hall (j : Nat) : (phase j, frame u z j, frame u p (a+d*j),
      frame u q (a+d*j)) ∈ table u d := by
    induction j with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, p, q, fromBits_frame g hx, fromBits_frame g hy]
      exact ht
    | succ j ih =>
      have he : a+d*j+v = d*(j+v) := by rw [Nat.mul_add]; omega
      have ht' := (invariant g hd ih).2 (L (j+v)) (hmask _)
      have hb : (step u v (L (j+v)) (frame u z j)).testBit 0 = z (j+v) := by
        rw [← hl.slide g (by omega), frame_last g]
        have := g.pos
        rw [show j+1+(v-1) = j+v by omega]
      have hphase : phase (j+1) = (phase j + 1)%d := by
        unfold phase
        rw [Nat.mod_add_mod, show j+1+v+k = j+v+k+1 by omega]
      rw [hphase, hl.slide g (by omega), Nat.mul_succ, ← Nat.add_assoc,
        jump g hd hu hf hp (by omega) he, jump g hd hu hf hq (by omega) he]
      simp only [next, hb] at ht'
      exact ht'
  have hne := (invariant g hd (hall c)).1
  have hmul : c ≤ d*c := by rcases hd with rfl | rfl <;> omega
  have eq (x : Nat) (hx : a+d*c ≤ x) : p x = q x := hs a p q hp hq x (by omega)
  apply hne
  simp only [frame, eq _ (by omega : a+d*c ≤ a+d*c),
    eq _ (by omega : a+d*c ≤ a+d*c+1), eq _ (by omega : a+d*c ≤ a+d*c+2),
    eq _ (by omega : a+d*c ≤ a+d*c+3)]

end IMark.Long.Rank.SingleTrack
