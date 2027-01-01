import IMark.Research.GrowthStars
import IMark.Research.ScaleTransfer
import IMark.Research.Multiples

/-!
# Marking nonzero weight residues near every extra losing heap

The weight rises by at most one per step in a fixed progression. On
steps coprime to six, every strictly positive weight must rise by one.
Thus a string of five weights all divisible by m > 1 forces a genuine
losing heap at its end. The ordinary progressions inherit interior
from the extra losing heaps, even with this coarsened observation.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Rank Multiples OutcomeLoss IMark.GrowthScale

variable {u v x n m a c t b A : Nat} {P : Nat → Prop}

private theorem cannot_rise (hm : 1 < m) (ha : a%m=0) (hc : c%m=0)
    (inc : a ≤ c+1) : a < c+1 := by
  by_cases eq : a=c+1
  · rw [eq,Nat.add_mod,hc,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hm] at ha
    omega
  omega

private theorem step (g : Star u v) (hm : 1 < m) (lo : 5 ≤ n)
    (now : weight u v n%m=0) (prev : weight u v (n-5)%m=0)
    (high : 0 < weight u v n) : 0 < weight u v (n-5) ∧ (2 ∣ n ∨ 3 ∣ n) := by
  have jump := cannot_rise hm now prev
    (rise g.pos.1 g.pos.2 (by unfold Star at g; omega) lo)
  refine ⟨by omega,?_⟩
  by_cases even : 2 ∣ n
  · exact Or.inl even
  obtain ⟨j,x,eq,_,price⟩ := jump_odd lo even jump
  cases j with
  | zero => simp at price; omega
  | succ j =>
    rw [Nat.pow_succ',Nat.mul_assoc] at eq
    exact Or.inr ⟨_,eq⟩

/-- The contrapositive says that a nonzero position always has a
nonzero weight residue among itself and its four predecessors. -/
theorem five (g : Star u v) (hm : 1 < m) (lo : 20 ≤ n)
    (miss : ∀ i, i ≤ 4 → weight u v (n-5*i)%m=0) : value u v n=0 := by
  apply Classical.byContradiction
  intro bad
  have skip (i : Nat) (hi : i < 4) (hz : 0 < weight u v (n-5*i)) :
      0 < weight u v (n-5*(i+1)) ∧ (2 ∣ n-5*i ∨ 3 ∣ n-5*i) := by
    have eq : n-5*i-5=n-5*(i+1) := by omega
    have s := step g hm (by omega) (miss i (by omega)) (by rw [eq];exact miss _ hi) hz
    rwa [eq] at s
  obtain ⟨a,t₀⟩ := skip 0 (by decide) (weight_pos.mpr bad)
  obtain ⟨b,t₁⟩ := skip 1 (by decide) a
  obtain ⟨c,t₂⟩ := skip 2 (by decide) b
  obtain ⟨_,t₃⟩ := skip 3 (by decide) c
  omega

private theorem side (g : Star u v) (hit : extra u v x) :
    ∃ s, (s=u ∨ s=v) ∧ Matching.Ideal u v (x+s) ∧ value u v (x+s) ≠ 0 := by
  obtain ⟨wrong,z⟩ := hit
  by_cases left : Matching.Ideal u v (x+u)
  · exact ⟨u,.inl rfl,left,Tracks.add_u_ne g.pos.1 z⟩
  refine ⟨v,.inr rfl,?_,Tracks.add_v_ne (Nat.lt_trans g.pos.1 g.pos.2) z⟩
  unfold Matching.Ideal at *
  unfold Star at g
  omega

/-- One ordinary residue already contains a full interval of normalized
limit positions of the nondivisible weights. -/
theorem markers (g : Star u v) (hb : 1 < b) (hm : 1 < m)
    (full : Interior b (extra u v))
    (seen : ∀ n, A ≤ n → Matching.Ideal u v n → weight u v n%m ≠ 0 → P n) :
    ∃ t, (t=u ∨ t=v) ∧ Interior b (fun n => n%5=t ∧ P n) := by
  have moved : Interior b (fun n => Matching.Ideal u v n ∧ P n) := by
    apply full.near (N := A+20) (D := 1) (E := 20) hb
    intro x hx hit
    obtain ⟨s,flag,tag,nonzero⟩ := side g hit
    have size : 0 < s ∧ s < 5 := by unfold Star at g; omega
    have no := fun h => nonzero (five g hm (by omega) h)
    obtain ⟨i,bad⟩ := Classical.not_forall.mp no
    obtain ⟨hi,mark⟩ := Classical.not_imp.mp bad
    have ok : Matching.Ideal u v (x+s-5*i) := by unfold Matching.Ideal at *;omega
    exact ⟨1,x+s-5*i,by decide,by decide,⟨ok,seen _ (by omega) ok mark⟩,by omega,by omega⟩
  let F := fun i n => n%5=(if i=0 then u else v) ∧ P n
  have cover (n : Nat) (h : Matching.Ideal u v n ∧ P n) : ∃ i, i < 2 ∧ F i n := by
    rcases h with ⟨h|h,p⟩
    · exact ⟨0,by decide,h,p⟩
    exact ⟨1,by decide,h,p⟩
  obtain ⟨i,_,inside⟩ := moved.piece hb F cover
  exact ⟨if i=0 then u else v,by split <;> simp,inside⟩

end IMark.Long.OffsetGrid.WeightPrefix
