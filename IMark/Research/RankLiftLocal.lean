import IMark.Research.RankLiftBook
import IMark.Research.RankLiftFault
import IMark.Research.FiniteRules

/-!
# From the checked local certificate to the phase rules
-/

namespace IMark.Long.Rank.Lift

variable {a n g : Nat} {f : Nat → Nat}

/-- Every row is above the start, including the three positions read
before its first update. -/
theorem valid_to (hf : Follows 2 3 a f)
    (hs : ∀ m, a ≤ m → m ≤ n + 52 →
      ∃ i, i < 3 ∧ zeroAt (value 2 3) (m+i) ≠ zeroAt f (m+i))
    (hn : 36*(a+100) ≤ n) : Valid n := by
  intro s g h bad
  let x : Local.Witness := ⟨a, f, hf, n, hs, hn, s, g, h, bad⟩
  exact Local.impossible x.models

theorem valid (hf : Follows 2 3 a f) (hs : Separate a f)
    (hn : 36*(a+100) ≤ n) : Valid n :=
  valid_to hf (fun m hm _ => hs m hm) hn

private theorem first (hg : 1 ≤ g) (hl : g ≤ 20) (hp : Pair (n-g)) :
    ∃ i, Phase.Recent Pair n i := by
  induction g using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, 1 ≤ j ∧ j < i ∧ Pair (n-j)
    · obtain ⟨j,h₁,h₂,h₃⟩ := h
      exact ih j h₂ h₁ (by omega) h₃
    exact ⟨i, hg, hl, hp, fun j h₁ h₂ he => h ⟨j,h₁,h₂,he⟩⟩

private theorem from_general (h : Phase.Recent Pair n g) : Recent n g :=
  ⟨h.pos, h.le, h.hit, h.clear⟩

theorem of_valid {N M : Nat} (hv : ∀ n, N ≤ n → n ≤ M → Valid n) :
    Phase.Band Pair 2 1 2 N M := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn hm
    apply Classical.byContradiction
    intro h
    apply hv n hn hm 0 1 1
    exact .gap fun i hi hl he => h (first hi hl he)
  · intro n g hn hm hg hp
    simp only [Int.one_mul]
    apply Classical.byContradiction
    exact fun h => hv n hn hm 1 g 1 (.jump (from_general hg) hp h)
  · intro s n g h h₀ hn hm hg hh hp
    have he : Phase.old 1 2 s (n%base s) g h = old s (n%base s) g h := by
      unfold Phase.old old
      rw [Int.one_mul, Int.one_mul,
        show ((n%base s : Nat) : Int) - g + 2 = 2 + (n%base s : Nat) - g by omega,
        show (off (n%base s) : Int) - h + 2 = 2 + (off (n%base s) : Int) - h by omega]
    rw [he, Phase.change]
    simp only [Int.one_mul]
    apply Classical.byContradiction
    intro bad
    exact hv n hn hm s g h (.link h₀ (from_general hg) (from_general hh) hp bad)
  · intro n hn hm hz
    apply Classical.byContradiction
    intro h
    apply hv n hn hm 6 1 1
    refine .isolated (by simp [zeroAt,hz]) ?_
    intro i hi hi'
    exact ⟨fun he => h ⟨i,hi,hi',Or.inl he⟩, fun he => h ⟨i,hi,hi',Or.inr he⟩⟩
  · intro n s hn hm h₀ hd
    apply Classical.byContradiction
    intro h
    apply hv n hn hm s 1 1
    refine .side h₀ hd ?_
    intro r hr i hi hp
    have hw : Phase.zone 1 2 s i :=
      Classical.byContradiction fun he => h ⟨r,i,hr,hi,hp,he⟩
    unfold Phase.zone at hw
    simp only [Int.one_mul] at hw
    unfold zone
    split <;> split at hw <;> omega

theorem local_rules (hf : Follows 2 3 a f) (hs : Separate a f) :
    Phase.Rules Pair 2 1 2 (36*(a+100)) := by
  have h (M : Nat) : Phase.Band Pair 2 1 2 (36*(a+100)) M :=
    of_valid (fun _ hn _ => valid hf hs hn)
  exact ⟨fun n hn => (h n).gap n hn (Nat.le_refl _),
    fun n g hn => (h n).jump n g hn (Nat.le_refl _),
    fun s n g t hs hn => (h n).link s n g t hs hn (Nat.le_refl _),
    fun n hn => (h n).isolated n hn (Nat.le_refl _),
    fun n s hn => (h n).side n s hn (Nat.le_refl _)⟩

end IMark.Long.Rank.Lift
