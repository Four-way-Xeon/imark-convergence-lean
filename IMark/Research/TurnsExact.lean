import IMark.Research.TurnsPair
import IMark.Research.SparseRouting

/-!
# Exact zero synchronization by one scalar cost

After a short preceding reset, the two selected seed histories are
000 and 001. At a true positive position, a discrepancy is a path to
that position. At a true zero it is a path to one of its subtraction
followers. Including that final move accounts for the entire delay.
-/

namespace IMark.Long.Rank.Turns

open Sparse Transfer.Local23.Bridge

variable {a s t n c d : Nat}

abbrev real23 := bit 0 (value 2 3)

/-- A path may finish at a nonzero or prevent a true zero one move later. -/
def Finish (s t : Nat) :=
  (real23 t = false ∧ Path 2 3 gate23 s t) ∨
  (real23 t = true ∧ ∃ d, (d = 2 ∨ d = 3) ∧ d ≤ t ∧
    Path 2 3 gate23 s (t-d))

theorem Finish.error (h : Finish s t) (hs : 2 ≤ s)
    {q : Nat → Bool} (hq : Tracks 2 3 (s-2) gate23 q) (hseed : q s = true) :
    q t ≠ real23 t := by
  rintro he
  rcases h with ⟨hp,path⟩ | ⟨hp,d,hd,ht,path⟩
  · have e := path.transmit family23 hq (by omega) hseed
    rw [he,hp] at e
    contradiction
  have e := path.transmit family23 hq (by omega) hseed
  have := path.le family23
  rw [← he,hq t (by omega)] at hp
  rcases hd with rfl|rfl <;> simp [e] at hp

private theorem selected (ha : Previous 2 3 a) (ht : a+(width 2-1) ≤ t) :
    seeded a 0 t = real23 t ∧ seeded a 4 t = bit 0 (guess 2 3 a 0) t := by
  have hv := ha.1
  have h₀ := routing star23 ha (seeded_track (by omega) 0) t ht
  have h₁ := routing star23 ha (seeded_track (by omega) 4) t ht
  have e₀ : chooseZero 2 3 a (seeded a 0) = false := seeded_at (i := 2) (by decide)
  have e₁ : chooseZero 2 3 a (seeded a 4) = true := seeded_at (i := 2) (by decide)
  rw [e₀,ite_eq_right (by decide)] at h₀
  rw [e₁,ite_eq_left rfl] at h₁
  exact ⟨h₀,h₁⟩

/-- The only input from the initial seed that survives the short
prefix is its final bit. -/
theorem late_iff (ha : Previous 2 3 a) (ht : a+(width 2-1)+3 ≤ t) :
    bit 0 (guess 2 3 a 0) t ≠ real23 t ↔ Finish (a+2) t := by
  have hv := ha.1
  have hp := real_tracks 0 0
  have hq := seeded_track (a := a) (by omega) 4
  have path (m) (hm : a+(width 2-1) ≤ m) (hx : seeded a 4 m = true)
      (hy : real23 m = false) : Path 2 3 gate23 (a+2) m :=
    seeded_path (by omega) (by omega) hx ((selected ha hm).1.trans hy)
  rw [← (selected ha (by omega : a+(width 2-1) ≤ t)).2]
  constructor
  · intro ne
    cases he : real23 t with
    | false =>
      have hx : seeded a 4 t = true := by cases e : seeded a 4 t <;> simp_all
      exact .inl ⟨he,path t (by omega) hx he⟩
    | true =>
      have hx : seeded a 4 t = false := by cases e : seeded a 4 t <;> simp_all
      refine .inr ⟨he,?_⟩
      change bit 0 G t = true at he
      rw [hp t (by omega)] at he
      simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at he
      rw [hq t (by omega),show gate23 t = false from he.1.1] at hx
      simp only [Bool.false_or, Bool.not_eq_false',Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · exact ⟨2,.inl rfl,by omega,path _ (by omega) hx he.1.2⟩
      · exact ⟨3,.inr rfl,by omega,path _ (by omega) hx he.2⟩
  · intro h
    exact h.error (by omega) (by rw [Nat.add_sub_cancel]; exact hq)
      (seeded_at (i := 2) (by decide))

def extra (d h : Nat) := if 0 < h then h+d else 0

/-- A cost of zero cannot be extended. At a real zero only one final
subtraction needs to be added. -/
def finalScore23 (t : Nat) :=
  max (score23 t) (if real23 t then
    max (extra 2 (score23 (t-2))) (extra 3 (score23 (t-3))) else 0)

private theorem cost23 (hs : 2 ≤ s) (path : Path 2 3 gate23 s t)
    (ht : real23 t = false) : t+3 ≤ s+score23 t :=
  path.cost family23 (real_tracks 0 0) (by omega) ht

theorem Finish.cost (h : Finish s t) (hs : 2 ≤ s) : t+3 ≤ s+finalScore23 t := by
  rcases h with ⟨ht,path⟩ | ⟨ht,d,hd,hl,path⟩
  · have := cost23 hs path ht
    unfold finalScore23
    omega
  have he := path.le family23
  have hp := real_tracks 0 0
  have hx : real23 (t-d) = false := by
    change bit 0 G t = true at ht
    rw [hp t (by omega)] at ht
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff] at ht
    rcases hd with rfl|rfl
    · exact ht.1.2
    · exact ht.2
  have := cost23 hs path hx
  rw [finalScore23,ite_eq_left ht]
  have hz : extra d (score23 (t-d)) = score23 (t-d)+d := by
    rw [extra,ite_eq_left (by omega)]
  rcases hd with rfl|rfl <;> rw [hz] <;> omega

theorem Finish.lower (h : Finish s t) (hs : 2 ≤ s) (hc : Sync 2 3 c gate23) :
    t+3 ≤ s+c := by
  have hq := zero_tracks (guess_zero_legal star23 (s-2)).1
  have bad := h.error hs hq (by rw [bit,guess,ite_eq_right (by omega)]; rfl)
  by_cases hl : s-2+c ≤ t
  · exact False.elim (bad (hc _ _ _ hq (real_tracks 0 (s-2)) _ hl))
  omega

theorem finalScore_of_sync23 (hc : Sync 2 3 c gate23) (t : Nat) :
    finalScore23 t ≤ c := by
  have extend (d) (hd : d = 2 ∨ d = 3) (ht : real23 t = true) :
      extra d (score23 (t-d)) ≤ c := by
    unfold extra
    split
    · rename_i h
      obtain ⟨s,hs,path,_,he⟩ := attained family23 h
      change s+score23 (t-d) = t-d+3 at he
      have := path.le family23
      have f : Finish s t := .inr ⟨ht,d,hd,by omega,path⟩
      have := f.lower (by omega) hc
      omega
    omega
  rw [finalScore23]
  have := score_of_sync23 hc t
  split
  · rename_i ht
    have := extend 2 (.inl rfl) ht
    have := extend 3 (.inr rfl) ht
    omega
  omega

theorem sync_iff_finalScore23 :
    Sync 2 3 c gate23 ↔ ∀ t, finalScore23 t ≤ c := by
  refine ⟨finalScore_of_sync23,?_⟩
  intro h
  have lower := IMark.Long.lower23 _ (bound_of_score23 (c := c)
    (fun t => Nat.le_trans (Nat.le_max_left _ _) (h t)))
  apply (sync_iff_birth star23).mpr
  intro a ha
  have := width_range star23
  apply (local_test star23 ha (by omega)).mp
  apply (local_iff star23 (Nat.le_of_lt ha.1)).mpr
  intro p q hp hq t ht
  have correct : bit 0 (guess 2 3 a 0) t = real23 t := by
    apply Classical.byContradiction
    intro ne
    have e := ((late_iff ha (by omega : a+(width 2-1)+3 ≤ t)).mp ne).cost (by omega)
    have := h t
    omega
  rw [routing star23 ha hp t (by omega), routing star23 ha hq t (by omega)]
  unfold real23 at correct
  split <;> split <;> simp [correct]

end IMark.Long.Rank.Turns
