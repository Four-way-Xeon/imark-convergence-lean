import IMark.Research.ResetWord

/-!
# Reproducing every Boolean trajectory from one fixed seed

Fix *any* seed s, independently of the blocking word. For either starred
subtraction rule, every possible input trajectory has exactly the same
tail as a copy of s started a little later. Ten shifts suffice for {1,4}
and six for {2,3}. These are worst cases over all words and all choices
of the fixed seed.
-/

namespace IMark.Long.Rank

variable {u v a b n k s x : Nat} {p q B : Nat → Bool} {ys : List Nat}

def span (u : Nat) := if u = 1 then 10 else 6

def Captures (u v s k : Nat) : Prop :=
  ∀ B a p, Tracks u v a B p →
    ∃ b, a ≤ b ∧ b ≤ a+k ∧ Same p (fromBits u v b B s) (a+k)

namespace OneSeed

-- x is the current history of the unknown initial state, and ys are
-- the histories reached from the fixed seed at the available starts.
private def check (u v s : Nat) : Nat → Nat → List Nat → Bool
  | 0, x, ys => ys.contains x
  | k+1, x, ys =>
    ys.contains x || [false,true].all fun z =>
      check u v s k (step u v z x) (s :: ys.map (step u v z))

private def cert (u v : Nat) :=
  (List.range (2^v)).all fun s =>
    (List.range (2^v)).all fun x => check u v s (span u) x [s]

set_option maxHeartbeats 7000000 in
private theorem verified14 : cert 1 4 = true := by decide +kernel

private theorem verified23 : cert 2 3 = true := by decide +kernel

private def Reached (u v s a n : Nat) (B : Nat → Bool) (ys : List Nat) : Prop :=
  ∀ y ∈ ys, ∃ b, a ≤ b ∧ b ≤ n ∧ frame u (fromBits u v b B s) n = y

private theorem advance (g : Star u v) (hs : s < 2^v) (ha : a ≤ n)
    (h : Reached u v s a n B ys) :
    Reached u v s a (n+1) B (s :: ys.map (step u v (B (n+v)))) := by
  intro y hy
  rcases List.mem_cons.mp hy with e|e
  · exact ⟨n+1, by omega, by omega, by rw [e, fromBits_frame g hs]⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp e
  obtain ⟨b, hb, hbn, he⟩ := h i hi
  exact ⟨b, hb, by omega, by rw [(fromBits_tracks g B b s).slide g hbn, he]⟩

private theorem sound (g : Star u v) (hs : s < 2^v) (hp : Tracks u v a B p)
    (ha : a ≤ n) (hy : Reached u v s a n B ys)
    (h : check u v s k (frame u p n) ys = true) :
    ∃ b, a ≤ b ∧ b ≤ n+k ∧ Same p (fromBits u v b B s) (n+k) := by
  induction k generalizing n ys
  all_goals
    have done (hm : frame u p n ∈ ys) (m : Nat) (hn : n ≤ m) :
        ∃ b, a ≤ b ∧ b ≤ m ∧ Same p (fromBits u v b B s) m := by
      obtain ⟨b, hb, hbn, he⟩ := hy _ hm
      exact ⟨b, hb, by omega, same_of_frame g (hp.restrict ha)
        ((fromBits_tracks g B b s).restrict hbn) (Nat.le_refl _) hn he.symm⟩
    simp only [check, Bool.or_eq_true, List.contains_iff_mem, List.all_eq_true] at h
  · exact done h _ (by omega)
  · rename_i k ih
    rcases h with h | h
    · exact done h _ (by omega)
    have hm : B (n+v) ∈ [false,true] := by cases B (n+v) <;> simp
    have hnext := h _ hm
    rw [← hp.slide g ha] at hnext
    rw [show n+(k+1) = n+1+k by omega]
    exact ih (by omega) (advance g hs ha hy) hnext

theorem captures (g : Star u v) (hs : s < 2^v) : Captures u v s (span u) := by
  intro B a p hp
  have h : cert u v = true := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact verified14
    · exact verified23
  simp only [cert, List.all_eq_true, List.mem_range] at h
  apply sound g hs hp (Nat.le_refl a) _ (h s hs _ (frame_lt g _ _))
  intro y hy
  rw [List.mem_singleton.mp hy]
  exact ⟨a, by omega, by omega, fromBits_frame g hs⟩

/-- If every pair of consecutive copies eventually agrees, all binary
starts synchronize. The two copies use precisely the same fixed seed. -/
def Adjacent (u v s k : Nat) (B : Nat → Bool) : Prop :=
  ∀ a, Same (fromBits u v a B s) (fromBits u v (a+1) B s) (a+k)

theorem adjacent_of_sync (g : Star u v) (h : Sync u v k B) :
    Adjacent u v s (k+1) B := by
  intro a n hn
  exact h (a+1) _ _ ((fromBits_tracks g B a s).restrict (by omega))
    (fromBits_tracks g _ _ _) n (by omega)

theorem sync_of_adjacent (g : Star u v) (hs : s < 2^v) (h : Adjacent u v s k B) :
    Sync u v (span u+k) B := by
  intro a p q hp hq n hn
  have all (b) (ha : a ≤ b) (hb : b ≤ a+span u) :
      fromBits u v a B s n = fromBits u v b B s n := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ha
    induction j with
    | zero => rfl
    | succ i ih =>
      rw [Nat.add_succ]
      exact (ih (by omega) (by omega)).trans (h (a+i) n (by omega))
  have eq (p) (hp : Tracks u v a B p) : p n = fromBits u v a B s n := by
    obtain ⟨b, ha, hb, e⟩ := captures g hs B a p hp
    exact (e n (by omega)).trans (all b ha hb).symm
  exact (eq p hp).trans (eq q hq).symm

theorem sync_iff_adjacent (g : Star u v) (hs : s < 2^v) :
    (∃ k, Sync u v k B) ↔ ∃ k, Adjacent u v s k B := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨_, adjacent_of_sync g h⟩
  · rintro ⟨k,h⟩
    exact ⟨_, sync_of_adjacent g hs h⟩

private theorem frame_eq (g : Star u v) (hs : s < 2^v) (ha : a ≤ n) :
    frame u (fromBits u v a B s) n = feed u v s (letters B v a (n-a)) := by
  have h := feed_letters (k := n-a) g (fromBits_tracks g B a s)
  rw [fromBits_frame g hs, Nat.add_sub_cancel' ha] at h
  exact h.symm

-- The word begins at the first update. The first letter is the low bit.
private def word (v x i : Nat) : Bool := x.testBit (i-v)

private def defeats (u v s t x k : Nat) :=
  (List.range (k+1)).all fun b =>
    feed u v t (letters (word v x) v 0 k) !=
    feed u v s (letters (word v x) v b (k-b))

private theorem lower {t j : Nat} (g : Star u v) (hs : s < 2^v) (ht : t < 2^v)
    (h : defeats u v s t x j = true) (hc : Captures u v s k) : j < k := by
  by_cases he : k ≤ j
  · obtain ⟨b,_,hb,e⟩ := hc (word v x) 0 _ (fromBits_tracks g _ _ t)
    have eq : frame u (fromBits u v 0 (word v x) t) j =
        frame u (fromBits u v b (word v x) s) j := by
      unfold frame
      rw [e j (by omega), e (j+1) (by omega), e (j+2) (by omega), e (j+3) (by omega)]
    rw [frame_eq g ht (by omega), frame_eq g hs (by omega), Nat.sub_zero] at eq
    exact False.elim (bne_iff_ne.mp (List.all_eq_true.mp h b
      (List.mem_range.mpr (by omega))) eq)
  omega

private theorem defeat14 : defeats 1 4 15 14 87 9 = true := by decide +kernel
private theorem defeat23 : defeats 2 3 5 6 19 5 = true := by decide +kernel

theorem span_iff (g : Star u v) :
    (∀ s, s < 2^v → Captures u v s k) ↔ span u ≤ k := by
  constructor
  · intro h
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact lower (Or.inl ⟨rfl,rfl⟩) (by decide) (by decide) defeat14 (h 15 (by decide))
    · exact lower (Or.inr ⟨rfl,rfl⟩) (by decide) (by decide) defeat23 (h 5 (by decide))
  · intro hk s hs B a p hp
    obtain ⟨b,ha,hb,e⟩ := captures g hs B a p hp
    exact ⟨b,ha,by omega, fun i hi => e i (by omega)⟩

end OneSeed
end IMark.Long.Rank
