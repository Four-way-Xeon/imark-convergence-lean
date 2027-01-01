import IMark.Research.TernarySamples23Book
import IMark.Research.ThreeBridge23

/-!
# Recovering simultaneous nonzero observations from one losing centre

A zero at 60m, with m positive, forces two winning heaps in prescribed
residue classes modulo thirty. The two disjoint pairs of residues have
their own short lists of candidate indices.
-/

namespace IMark.Long.TernarySamples23

open Local Rank.Transfer.Check

/-- True selects 12 and 22. False selects 18 and 23. -/
def Hit (s : Bool) (y : Nat) : Prop :=
  value 2 3 (30*y+offset s) ≠ 0 ∧ value 2 3 (30*y+offset s+gap s) ≠ 0

instance {s : Bool} : DecidablePred (Hit s) := fun _ => by unfold Hit;infer_instance

def Picks (s : Bool) (m y : Nat) : Prop :=
  if s then y=12*m-1 ∨ y=4*m-1 ∨ y=18*m ∨ y=6*m ∨ y=2*m-1
  else y=18*m-1 ∨ y=18*m ∨ y=2*m-1 ∨ y=9*m-1

variable {s : Bool} {m y : Nat}

theorem extra_iff : Hit true y ↔ ¬ ThreeBridge23.Extra (30*y) := by
  unfold Hit ThreeBridge23.Extra
  rw [not_or]
  simp [offset,gap,Nat.add_assoc]

theorem pair_iff : Hit false y ↔
    value 2 3 (30*y+18) ≠ 0 ∧ value 2 3 (30*y+23) ≠ 0 := by
  unfold Hit
  simp [offset,gap,Nat.add_assoc]

theorem Picks.range (hm : 0 < m) (h : Picks s m y) : 2*m-1 ≤ y ∧ y ≤ 18*m := by
  unfold Picks at h
  split at h <;> omega

namespace Local

open ThreeBridge23.Local (heap scale atom env play)

private theorem locate (hm : 0 < m) (s : Bool) (k : Nat) :
    ∃ y, Picks s m y ∧ (slot s k).2 + gap s < 512 ∧
      heap (5*m-2) (slot s k).1 (slot s k).2 = 30*y+offset s := by
  cases s <;> simp only [slot,offset,gap,Picks,Bool.false_eq_true,ite_false,ite_true]
  · split
    · refine ⟨18*m-1,by omega,by decide,?_⟩
      change 108*(5*m-2)+204 = _
      omega
    split
    · refine ⟨18*m,by omega,by decide,?_⟩
      change 108*(5*m-2)+234 = _
      omega
    split
    · refine ⟨2*m-1,by omega,by decide,?_⟩
      change 12*(5*m-2)+12 = _
      omega
    refine ⟨9*m-1,by omega,by decide,?_⟩
    change 54*(5*m-2)+96 = _
    omega
  split
  · refine ⟨12*m-1,by omega,by decide,?_⟩
    change 72*(5*m-2)+126 = _
    omega
  split
  · refine ⟨4*m-1,by omega,by decide,?_⟩
    change 24*(5*m-2)+30 = _
    omega
  split
  · refine ⟨18*m,by omega,by decide,?_⟩
    change 108*(5*m-2)+228 = _
    omega
  split
  · refine ⟨6*m,by omega,by decide,?_⟩
    change 36*(5*m-2)+84 = _
    omega
  refine ⟨2*m-1,by omega,by decide,?_⟩
  change 12*(5*m-2)+6 = _
  omega

private theorem at_atom (b r : Nat) {t : Nat} (ht : t < 512) :
    env b (atom r t) = decide (value 2 3 (heap b r t) = 0) := by
  unfold env atom
  rw [show (1+512*r+t-1)/512=r by omega,show (1+512*r+t-1)%512=t by omega]

private theorem observe_ok (hm : 0 < m) (none : ¬ ∃ y, Picks s m y ∧ Hit s y)
    (k : Nat) : Holds (env (5*m-2)) (observe s k) := by
  obtain ⟨y,hy,lt,at₁⟩ := locate hm s k
  have at₂ : heap (5*m-2) (slot s k).1 ((slot s k).2+gap s) =
      30*y+offset s+gap s := by
    unfold heap at *
    rw [← Nat.add_assoc,at₁]
  unfold observe
  dsimp only
  rw [holds_union,holds_pos,holds_pos,at_atom _ _ (by omega),at_atom _ _ lt,
    decide_eq_true_eq,decide_eq_true_eq,at₁,at₂]
  by_cases h : value 2 3 (30*y+offset s) = 0
  · exact .inl h
  exact .inr (Classical.byContradiction fun bad => none ⟨y,hy,h,bad⟩)

theorem projection (s : Bool) (hm : 0 < m) (hz : value 2 3 (60*m) = 0) :
    ∃ y, Picks s m y ∧ Hit s y := by
  apply Classical.byContradiction
  intro none
  apply impossible (s := s) (f := env (5*m-2))
  intro i
  unfold input
  dsimp only
  split
  · split
    · rw [holds_pos,at_atom _ _ (by decide),decide_eq_true_eq]
      change value 2 3 (12*(5*m-2)+24) = 0
      rwa [show 12*(5*m-2)+24=60*m by omega]
    exact observe_ok hm none _
  exact play _ _ _ _

end Local
end IMark.Long.TernarySamples23
