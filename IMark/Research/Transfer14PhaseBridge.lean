import IMark.Research.Transfer14PhaseFault
import IMark.Research.FiniteRules

/-!
# Passing from the checked local conditions to the integer phase rules
-/

namespace IMark.Long.Rank.Phase14

variable {n g N : Nat}

private theorem first (hg : 1 ≤ g) (hl : g ≤ 20) (hp : Pair (n-g)) :
    ∃ i, Phase.Recent Pair n i := by
  induction g using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, 1 ≤ j ∧ j < i ∧ Pair (n-j)
    · obtain ⟨j,h₁,h₂,h₃⟩ := h
      exact ih j h₂ h₁ (by omega) h₃
    exact ⟨i, hg, hl, hp, fun j h₁ h₂ he => h ⟨j,h₁,h₂,he⟩⟩

theorem band_of_valid {M : Nat} (valid : ∀ n, N ≤ n → n ≤ M → Valid n) :
    Phase.Band Pair 1 2 (-2) N M := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn hm
    apply Classical.byContradiction
    intro h
    apply valid n hn hm 0 1 1
    exact .gap fun i hi hl he => h (first hi hl he)
  · intro n g hn hm hg hp
    apply Classical.byContradiction
    exact fun h => valid n hn hm 1 g 1 (.jump hg hp h)
  · intro s n g j hs hn hm hg hh hp
    apply Classical.byContradiction
    exact fun h => valid n hn hm s g j (.link hs hg hh hp h)
  · intro n hn hm hz
    apply Classical.byContradiction
    intro h
    apply valid n hn hm 6 1 1
    refine .isolated (by simpa [zeroAt, Lift.zeroAt] using hz) ?_
    intro i hi hi'
    exact ⟨fun he => h ⟨i,hi,hi',Or.inl he⟩, fun he => h ⟨i,hi,hi',Or.inr he⟩⟩
  · intro n s hn hm hs hd
    apply Classical.byContradiction
    intro h
    apply valid n hn hm s 1 1
    refine .side hs hd ?_
    intro r hr i hi hp
    have row : ∃ y, Lift.rootRow y ∧ Lift.den y = den r := by
      rcases hr with rfl|rfl|rfl
      · exact ⟨5,by decide,by decide⟩
      · exact ⟨7,by decide,by decide⟩
      · exact ⟨8,by decide,by decide⟩
    obtain ⟨y,hy,he⟩ := row
    apply Classical.byContradiction
    exact fun hb => h ⟨y,i,hy,hi,by rwa [he],hb⟩

theorem rules_of_valid (valid : ∀ n, N ≤ n → Valid n) :
    Phase.Rules Pair 1 2 (-2) N := by
  have band (m) := band_of_valid (M := m) (fun n hn _ => valid n hn)
  exact ⟨fun n hn => (band n).gap n hn (Nat.le_refl _),
    fun n g hn => (band n).jump n g hn (Nat.le_refl _),
    fun s n g h hs hn => (band n).link s n g h hs hn (Nat.le_refl _),
    fun n hn => (band n).isolated n hn (Nat.le_refl _),
    fun n s hn => (band n).side n s hn (Nat.le_refl _)⟩

theorem pair_zero (m : Nat) (h : Pair m) : value 1 4 m = 0 := of_decide_eq_true h.1

end IMark.Long.Rank.Phase14
