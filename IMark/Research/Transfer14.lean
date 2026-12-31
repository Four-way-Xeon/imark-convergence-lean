import IMark.Research.Transfer14Book
import IMark.Research.Transfer14Model
import IMark.Research.TransferReverse
import IMark.Research.Tracks
import IMark.Research.TwoLayers

/-!
# Reducing the first starred game to the zero layer

If a one track has not joined the true one track, every aligned interior
window of 71 updates leaves two possible zero histories. The local lemma
uses the resolution certificate. Consecutive windows overlap in 35
updates. By the rank-two bound these windows can be spliced, giving a
global transfer with only additive overhead.
-/

namespace IMark.Long.Rank

namespace Transfer

open IMark.Long.Rank.Transfer.Local

variable {a b B i j d e n m c : Nat} {p : Nat → Bool}

private theorem star : Star 1 4 := Or.inl ⟨rfl, rfl⟩

private abbrev G := value 1 4
private abbrev gate := block 1 4

private theorem mex_hit (xs : List Nat) :
    mex xs = j ↔ ¬ mex xs < j ∧ j ∉ xs := by
  constructor
  · intro h
    exact ⟨by omega, by rw [← h]; exact mex_not_mem xs⟩
  · rintro ⟨h, hj⟩
    have : ¬ j < mex xs := fun h' => hj (mem_of_lt_mex h')
    omega

private theorem actual_tracks (j a : Nat) : Tracks 1 4 a (gate j) (bit j G) := by
  intro n hn
  have h := real_follows (u := 1) (v := 4) (by decide) (by decide) a n hn
  apply Bool.eq_iff_iff.mpr
  simp only [gate, block, bit, G, h, decide_eq_true_eq, mex_hit, List.mem_cons,
    Bool.not_eq_true', Bool.or_eq_false_iff]
  grind

private def signal (d j n : Nat) := n%d == 0 && bit j G (n/d)

private theorem gate_eq (hn : 0 < n) (hj : j < 2) :
    gate j n = ((j == 1 && bit 0 G n) || signal 2 j n || signal 3 j n) := by
  apply Bool.eq_iff_iff.mpr
  rw [gate, block, decide_eq_true_eq]
  simp only [bit, G, signal, decide_eq_true_eq, Bool.or_eq_true,
    Bool.and_eq_true, beq_iff_eq, divValues, List.mem_map, mem_divisions, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro (h|⟨q,⟨s,hs,_,_,hdiv,rfl⟩,he⟩)
    · exact Or.inl (Or.inl (by omega))
    rcases hs with rfl|rfl <;> omega
  · rintro ((h|⟨h,he⟩)|⟨h,he⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨_,⟨2,Or.inl rfl,by omega,hn,by omega,rfl⟩,he⟩
    · exact Or.inr ⟨_,⟨3,Or.inr rfl,by omega,hn,by omega,rfl⟩,he⟩

-- A zero track with the chosen seed window at B + 32.
private def probe (B s n : Nat) : Bool :=
  if B+36 ≤ n then !(gate 0 n || probe B s (n-1) || probe B s (n-4))
  else (seed s).testBit (B+35-n)
termination_by n
decreasing_by all_goals omega

private theorem probe_tracks (B s : Nat) : Tracks 1 4 (B+32) (gate 0) (probe B s) := by
  intro n hn
  rw [probe, ite_eq_left (by omega)]

-- For divisors 8 and 27 we encode the combined divisibility-and-value signal.
private def source (B d j i : Nat) : Bool :=
  if d = 8 then signal 2 j (B/4+i-4)
  else if d = 27 then signal 3 j (B/9+i-4)
  else bit j G (B/d+i-4)

private def diagram (B : Nat) (p : Nat → Bool) : Model where
  val := source B
  one i := p (B+i-4)
  zero s i := probe B s (B+32+i)
  active d i := (B/d+i) % (if d = 4 then 2 else 3) == 0

private theorem blocked_eq (h : 36 ∣ B) (hd : internal d) :
    (diagram B p).blocked d j i = (signal 2 j (B/d+i) || signal 3 j (B/d+i)) := by
  unfold internal at hd
  simp only [Model.blocked, diagram]
  congr 1
  · rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [source, signal, show ∀ x y : Nat, x + (y+4) - 4 = x+y by intros; omega] <;>
      congr 1 <;> first | congr 1 <;> omega | omega
  · rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [source, signal, show ∀ x y : Nat, x + (y+4) - 4 = x+y by intros; omega] <;>
      congr 1 <;> first | congr 1 <;> omega | omega

private theorem truth_law (h : 36 ∣ B) (hB : 36 ≤ B) (hd : internal d)
    (hj : j < 2) :
    (diagram B p).val d j (i+4) =
      !((j == 1 && (diagram B p).val d 0 (i+4)) ||
       (diagram B p).val d j (i+3) || (diagram B p).val d j i ||
       (diagram B p).blocked d j i) := by
  have h₀ : 4 ≤ B/d := by
    unfold internal at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have h₁ : d ≠ 8 ∧ d ≠ 27 := by unfold internal at hd; omega
  rw [blocked_eq h hd]
  simp only [diagram, source, ite_eq_right h₁.1, ite_eq_right h₁.2,
    show B/d+(i+4)-4 = B/d+i by omega, show B/d+(i+3)-4 = B/d+i-1 by omega]
  rw [actual_tracks j 0 (B/d+i) (by omega), gate_eq (by omega) hj]
  simp only [Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

private theorem other_law (h : 36 ∣ B) (hb : a+4 ≤ B) (hp : Tracks 1 4 a (gate 1) p) :
    (diagram B p).one (i+4) = !((diagram B p).val 1 0 (i+4) ||
      (diagram B p).one (i+3) || (diagram B p).one i || (diagram B p).blocked 1 1 i) := by
  rw [blocked_eq h (Or.inl rfl)]
  simp [diagram, source, show B+(i+4)-4 = B+i by omega, show B+(i+3)-4 = B+i-1 by omega]
  rw [hp (B+i) (by omega), gate_eq (by omega) (by decide)]
  simp [Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

private theorem different_law (ha : a+4 ≤ B) (hp : Tracks 1 4 a (gate 1) p)
    (hn : B+142 ≤ n) (hne : p n ≠ bit 1 G n) (lo : 3 ≤ i) (hi : i < 143) :
    ((diagram B p).different i || (diagram B p).different (i-1) ||
     (diagram B p).different (i-2) || (diagram B p).different (i-3)) = true := by
  apply Classical.byContradiction
  intro he
  have hf := Bool.eq_false_iff.mpr he
  simp only [Model.different, diagram, source, show ¬(1:Nat) = 8 by decide,
    show ¬(1:Nat) = 27 by decide, ↓reduceIte, Nat.div_one, Bool.or_eq_false_iff,
    bne_eq_false_iff_eq, show ∀ j, B+(j+4)-4 = B+j by intro; omega] at hf
  apply hne
  apply same_of_frame (b := B+i-3) (c := n) star hp (actual_tracks 1 a)
    (by omega) (by omega) _ n (Nat.le_refl _)
  simp only [frame, ↓reduceIte]
  rw [show B+i-3 = B+(i-3) by omega, show B+(i-3)+1 = B+(i-2) by omega,
    show B+(i-3)+2 = B+(i-1) by omega, show B+(i-3)+3 = B+i by omega,
    hf.1.1.1, hf.1.1.2, hf.1.2, hf.2]

private theorem separated_law (B i : Nat) :
    ¬ ((diagram B p).val 12 0 (i+4) = true ∧ (diagram B p).val 12 0 (i+5) = true) := by
  simp only [diagram, source, bit, G, show ¬(12:Nat) = 8 by decide,
    show ¬(12:Nat) = 27 by decide, ↓reduceIte, decide_eq_true_eq]
  rintro ⟨h₁,h₂⟩
  exact (IMark.Long.Tracks.add_u_ne (by decide) h₁)
    (by rwa [show B/12+(i+4)-4+1 = B/12+(i+5)-4 by omega])

private theorem phase_law (hd : (d = 4 ∧ e = 2) ∨ (d = 9 ∧ e = 3))
    (hv : (diagram B p).val (d*e) j (i+4) = true) :
    (diagram B p).active d (i%e) = true := by
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [diagram, source, signal] at hv ⊢ <;> omega

private theorem exclusive_law (hd : (d = 4 ∧ e = 2) ∨ (d = 9 ∧ e = 3))
    (hij : i < j) (hj : j < e) :
    ¬ ((diagram B p).active d i = true ∧ (diagram B p).active d j = true) := by
  rcases hd with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [diagram] <;> omega

private theorem probe_law (h : 36 ∣ B) (s : Nat) (hi : 4 ≤ i) :
    (diagram B p).zero s i =
      !((diagram B p).zero s (i-1) || (diagram B p).zero s (i-4) ||
        (diagram B p).blocked 1 0 (32+i)) := by
  rw [blocked_eq h (Or.inl rfl)]
  simp only [diagram, Nat.div_one]
  rw [probe_tracks B s (B+32+i) (by omega), gate_eq (by omega) (by decide),
    show B+32+i-1 = B+32+(i-1) by omega, show B+32+i-4 = B+32+(i-4) by omega,
    Nat.add_assoc B 32 i]
  simp only [show (0 == 1) = false by rfl, Bool.false_and, Bool.false_or,
    Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

private theorem laws (h : 36 ∣ B) (hB : 36 ≤ B) (ha : a+4 ≤ B)
    (hp : Tracks 1 4 a (gate 1) p) (hn : B+142 ≤ n) (hne : p n ≠ bit 1 G n)
    (hy : Agree 1 4 (gate 0) (B+32) (B+103)) : (diagram B p).Laws where
  actual := fun _ hd _ hj _ _ => truth_law h hB hd hj
  other := fun _ _ => other_law h ha hp
  different_in := fun _ lo hi => different_law ha hp hn hne lo hi
  separated := fun i _ => separated_law B i
  enabled := fun _ _ hd _ _ _ _ => phase_law hd
  unique := fun _ _ hd _ _ hi hj => exclusive_law hd hi hj
  initial := by
    intro s _ i hi
    simp only [diagram]
    rw [probe, ite_eq_right (by omega), show B+35-(B+32+i) = 3-i by omega]
  update := fun s _ _ hi _ => probe_law h s hi
  merged := by
    intro s _ i hi _
    simp only [diagram, source, show ¬(1:Nat) = 8 by decide,
      show ¬(1:Nat) = 27 by decide, ↓reduceIte, Nat.div_one]
    rw [show B+(36+i)-4 = B+32+i by omega]
    exact hy _ _ (probe_tracks B s) (actual_tracks 0 (B+32)) _ (by omega)

/-- A surviving discrepancy at level one leaves two zero tails on each
aligned interior interval. The endpoint is the first of four output bits. -/
theorem local_split (h : 36 ∣ B) (hB : 36 ≤ B) (ha : a+4 ≤ B)
    (hp : Tracks 1 4 a (block 1 4 1) p) (hn : B+142 ≤ n)
    (hne : p n ≠ bit 1 (value 1 4) n) :
    ¬ Agree 1 4 (block 1 4 0) (B+32) (B+103) := by
  intro hy
  exact impossible (Model.satisfies (laws h hB ha hp hn hne hy))

/-- Successive aligned windows of surviving disagreement can be joined. -/
theorem long_split (h : 36 ∣ B) (hB : 36 ≤ B) (ha : a+4 ≤ B)
    (hp : Tracks 1 4 a (gate 1) p) (hne : p n ≠ bit 1 G n)
    (k : Nat) (hn : B+36*k+142 ≤ n) :
    ¬ Agree 1 4 (gate 0) (B+32) (B+36*k+103) := by
  induction k with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero] using local_split h hB ha hp (n := n)
      (by omega) hne
  | succ k ih =>
    apply splice twoTracks14 (c := B+36*(k+1)+32) (b := B+36*k+103)
      (by omega) (by omega) (by omega) (ih (by omega))
    exact local_split (by omega) (by omega) (by omega) hp hn hne

private theorem match_one (h : Sync 1 4 c (gate 0)) (hp : Tracks 1 4 a (gate 1) p)
    (hn : a+(c+145) ≤ n) : p n = bit 1 G n := by
  have hc := zero_sync_lower star h
  let m := 36*((a+39)/36)
  let k := c/36-1
  have hm : 36 ∣ m ∧ 36 ≤ m ∧ a+4 ≤ m ∧ m ≤ a+39 := by unfold m; omega
  apply Classical.byContradiction
  intro hne
  apply long_split hm.1 hm.2.1 hm.2.2.1 hp hne k (by unfold k; omega)
  intro x y hx hy i hi
  exact h _ _ _ hx hy i (by unfold k at hi; omega)

end Transfer

variable {c : Nat}

/-- The remaining one layer of the first starred game costs at most
145 more steps than its zero layer. -/
theorem transfer14 (h : Sync 1 4 c (block 1 4 0)) :
    Sync 1 4 (c+145) (block 1 4 1) := by
  intro a p q hp hq n hn
  exact (Transfer.match_one h hp hn).trans (Transfer.match_one h hq hn).symm

theorem bound_of_zero14 (h : Sync 1 4 c (block 1 4 0)) :
    PaperBound 1 4 (2*c+205) := by
  have he : 2*c+205 = c+(c+145)+High.delay 1 := by
    change 2*c+205 = c+(c+145)+60
    omega
  rw [he]
  exact bound_of_low (Or.inl ⟨rfl,rfl⟩) (by omega) h (transfer14 h)

/-- The existence of a uniform bound in the first starred game is
equivalent to uniform synchronization of its zero layer alone. -/
theorem bound_iff_zero14 :
    (∃ c, PaperBound 1 4 c) ↔ ∃ c, Sync 1 4 c (block 1 4 0) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_, zero_of_bound (Or.inl ⟨rfl,rfl⟩) h⟩
  · rintro ⟨c,h⟩
    exact ⟨_, bound_of_zero14 h⟩
/-- A bounded gap between successful 36-step zero tests is both
necessary and sufficient for full uniform convergence. -/
theorem bound_iff_gaps14 :
    (∃ c, PaperBound 1 4 c) ↔ ∃ r, BoundedGaps 1 4 (block 1 4 0) 36 r := by
  rw [bound_iff_zero14]
  constructor
  · rintro ⟨c,h⟩
    have hc := zero_sync_lower (Or.inl ⟨rfl,rfl⟩) h
    exact ⟨c-36, gaps14.mp (by rwa [show 36+(c-36) = c by omega])⟩
  · rintro ⟨r,h⟩
    exact ⟨36+r, gaps14.mpr h⟩

end IMark.Long.Rank
