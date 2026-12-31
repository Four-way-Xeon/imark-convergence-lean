import IMark.Starred
import IMark.Research.TwoLayers
import IMark.Research.RankOne
import IMark.Research.RankSharp

/-!
# The two stars as bounded-gap problems for explicit short words

Use length 36 at {1,4} and length 28 at {2,3}. The same word test works
for either low layer. The two layers may reset at different places.
The bounds 35 and 27 for reducing from arbitrary initial windows to at
most two possibilities are sharp, already at level zero. This does not
claim that the word lengths themselves are optimal.
-/

namespace IMark.Long.Rank

variable {u v j a c k r : Nat} {B : Nat → Bool}

def width (u : Nat) := if u = 1 then 36 else 28

theorem two_low (g : Star u v) (hj : j < 2) :
    TwoTracks u v (block u v j) (width u - 1) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    have e : j = 0 ∨ j = 1 := by omega
  · rcases e with rfl|rfl
    · exact twoTracks14
    · exact LevelOne.rank14
  · rcases e with rfl|rfl
    · exact twoTracks23
    intro a p q t hp hq ht
    have weaken {p q : Nat → Bool} (h : Same p q (a+15)) :
        Same p q (a+(width 2-1)) := by
      change Same p q (a+27)
      exact fun n hn => h n (by omega)
    rcases LevelOne.rank23 a p q t hp hq ht with e|e|e
    · exact Or.inl (weaken e)
    · exact Or.inr (Or.inl (weaken e))
    · exact Or.inr (Or.inr (weaken e))

private theorem two_legal (h : TwoTracks u v (block u v 0) c) :
    TwoLegalTails u v c := by
  intro a p q t hp hq ht
  have eq {p q : Nat → Nat} (he : Same (bit 0 p) (bit 0 q) (a+c)) :
      ZeroTail p q (a+c) := by
    intro i hi
    simpa only [bit, decide_eq_true_eq] using Bool.eq_iff_iff.mp (he i hi)
  rcases h a _ _ _ (zero_tracks hp.1) (zero_tracks hq.1) (zero_tracks ht.1) with e|e|e
  · exact Or.inl (eq e)
  · exact Or.inr (Or.inl (eq e))
  · exact Or.inr (Or.inr (eq e))

theorem two_low_iff (g : Star u v) :
    (∀ j, j < 2 → TwoTracks u v (block u v j) c) ↔ width u - 1 ≤ c := by
  constructor
  · intro h
    have hz := two_legal (h 0 (by decide))
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact rank14_lower c hz
    · exact rank23_lower c hz
  · intro hc j hj a p q t hp hq ht
    have lift {p q : Nat → Bool} (h : Same p q (a+(width u-1))) : Same p q (a+c) :=
      fun n hn => h n (by omega)
    rcases two_low g hj a p q t hp hq ht with e|e|e
    · exact Or.inl (lift e)
    · exact Or.inr (Or.inl (lift e))
    · exact Or.inr (Or.inr (lift e))

theorem layer_iff_windows (g : Star u v) (hj : j < 2) :
    Sync u v (width u + r) (block u v j) ↔
      ∀ a, found u v (block u v j) a (width u) r = true := by
  have h : width u - 1 < width u := by unfold width; split <;> omega
  rw [sync_iff_gaps g (two_low g hj) h]
  simp only [found_iff g, BoundedGaps]

/-- At each starting position check the two blocking words separately.
An r of zero tests a single window for each layer. -/
def windows (u v a r : Nat) : Bool :=
  found u v (block u v 0) a (width u) r &&
  found u v (block u v 1) a (width u) r

theorem windows_of_bound (g : Star u v) (hc : PaperBound u v c) :
    ∀ a, windows u v a (2*v+c-width u) = true := by
  have hsize : width u ≤ 2*v+c := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := Long.lower14 c hc
      change 36 ≤ _
      omega
    · have := Long.lower23 c hc
      change 28 ≤ _
      omega
  have h (j) (hj : j < 2) : ∀ a,
      found u v (block u v j) a (width u) (2*v+c-width u) = true := by
    apply (layer_iff_windows g hj).mp
    rw [Nat.add_sub_cancel' hsize]
    exact to_layer g.pos.1 g.pos.2 hc j
  exact fun a => Bool.and_eq_true_iff.mpr ⟨h 0 (by decide) a, h 1 (by decide) a⟩

theorem bound_of_windows (g : Star u v) (hw : ∀ a, windows u v a r = true) :
    PaperBound u v (2 * (width u + r) + High.delay u) := by
  simp only [windows, Bool.and_eq_true] at hw
  have h₀ := (layer_iff_windows (j := 0) g (by decide)).mpr (fun a => (hw a).1)
  have h₁ := (layer_iff_windows (j := 1) g (by decide)).mpr (fun a => (hw a).2)
  rw [Nat.two_mul]
  exact bound_of_low g (by unfold Star at g; unfold width; split <;> omega) h₀ h₁

/-- Exact reduction. A finite check at one starting heap does not settle
the outer quantifiers. -/
theorem bound_iff_windows (g : Star u v) :
    (∃ c, PaperBound u v c) ↔ ∃ r, ∀ a, windows u v a r = true := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_, windows_of_bound g h⟩
  · rintro ⟨r,h⟩
    exact ⟨_, bound_of_windows g h⟩

end IMark.Long.Rank
