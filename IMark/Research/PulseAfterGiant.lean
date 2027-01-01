import IMark.Research.PulseAfterBound
import IMark.Research.SparseAlignedRays

/-!
# A numerical exclusion for all catalogues of the actual game

A previously verified loss at 5*2^63*3^93 is a centre. Consequently
any proposed finite catalogue for the game with the original opening
needs at least two different labels, at least one even label, and
at least one label strictly larger than 2^62*3^91. The last two
requirements need not be witnessed by the same label.
-/

namespace IMark.Long.Pulse.After

open SparseWaves.RayCode23

variable {L : Nat} {S : Nat → Prop}

theorem last_of_clear (h : Clear L) : ∃ t, Sparse.LastFive 2 3 t := by
  induction L with
  | zero => exact ⟨0,by decide,by decide +kernel,h⟩
  | succ n ih =>
    by_cases z : 5 ∣ n+1 ∧ value 2 3 (n+1) = 0
    · exact ⟨n+1,z.1,z.2,h⟩
    apply ih
    intro x lo d bad
    by_cases eq : x = n+1
    · subst x
      exact z ⟨d,bad⟩
    exact h x (by omega) d bad

theorem last_of_catalogue (p : Represents S (value 2 3)) :
    ∃ L, Sparse.LastFive 2 3 L := by
  obtain ⟨a,h⟩ := p.off
  exact last_of_clear (L := a) (fun x lo => h x (by omega))

theorem giant (h : Sparse.LastFive 2 3 L) : 90*(2^62*3^91) ≤ L := by
  have e : 90*(2^62*3^91) = 3*Sparse.rayCenter := by decide +kernel
  rw [e]
  exact Nat.le_of_not_gt fun lo =>
    h.2.2 _ lo (by decide +kernel) Sparse.triple_center_zero23

theorem necessary (p : Represents S (value 2 3)) :
    (∃ r, S r ∧ 2 ∣ r) ∧ ∃ r s, S r ∧ S s ∧ r ≠ s ∧ 2^62*3^91 < r := by
  obtain ⟨t,h⟩ := last_of_catalogue p
  have lo := giant h
  obtain ⟨r,s,hr,hs,ne,large⟩ := distinct_labels h p
  refine ⟨Even.even_label p,?_⟩
  rcases large with a|a
  · exact ⟨r,s,hr,hs,ne,by omega⟩
  exact ⟨s,r,hs,hr,Ne.symm ne,by omega⟩

theorem failure_iff : ¬ Rank.Pointwise 2 3 ↔
    ∃ S, Represents S (value 2 3) ∧ (∃ r, S r ∧ 2 ∣ r) ∧
      (∃ r s, S r ∧ S s ∧ r ≠ s ∧ 2^62*3^91 < r) ∧
      ∀ T, Represents T (value 2 3) → S = T := by
  constructor
  · intro h
    obtain ⟨s,p,even,uniq⟩ := Even.failure_iff.mp h
    exact ⟨s,p,even,(necessary p).2,uniq⟩
  rintro ⟨s,p,even,_,uniq⟩
  exact Even.failure_iff.mpr ⟨s,p,even,uniq⟩

end IMark.Long.Pulse.After
