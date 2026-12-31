import IMark.Research.Transfer14PhaseBook
import IMark.Research.Transfer14PhasePoint

/-!
# An exact recurrence criterion for pointwise convergence

All guesses in the first starred game eventually become correct, with a
settling time allowed to depend on the start, exactly when arbitrarily
large multiples of five have value zero. A uniform bound on the settling
time is a further question.
-/

namespace IMark.Long.Rank.Phase14

variable {a n : Nat} {f : Nat → Nat}

theorem valid (hf : Follows 1 4 a f) (hs : Separate a f)
    (hn : 1296*(a+100) ≤ n) : Valid n := by
  intro s g h bad
  let x : Local.Witness := ⟨a,f,hf,n,fun m ha _ => hs m ha,hn,s,g,h,bad⟩
  exact Local.impossible x.models

theorem local_rules (hf : Follows 1 4 a f) (hs : Separate a f) :
    Phase.Rules Pair 1 2 (-2) (1296*(a+100)) :=
  rules_of_valid fun _ hn => valid hf hs hn

theorem rules_of_failure (h : ¬ Pointwise 1 4) : ∃ N, Phase.Rules Pair 1 2 (-2) N := by
  obtain ⟨a,f,hf,hs⟩ := witness_of_failure h
  exact ⟨_,local_rules hf hs⟩

theorem not_pointwise_iff : ¬ Pointwise 1 4 ↔ NoFive := by
  constructor
  · intro h
    obtain ⟨_,rules⟩ := rules_of_failure h
    exact no_five_of_rules rules
  · exact failure_of_no_five

theorem pointwise_iff :
    Pointwise 1 4 ↔ ∀ N, ∃ m, N ≤ m ∧ 5 ∣ m ∧ value 1 4 m = 0 := by
  constructor
  · intro h N
    apply Classical.byContradiction
    intro he
    exact failure_of_no_five ⟨N,fun m hm hd hz => he ⟨m,hm,hd,hz⟩⟩ h
  · intro h
    apply Classical.byContradiction
    intro he
    obtain ⟨N,hN⟩ := not_pointwise_iff.mp he
    obtain ⟨m,hm,hd,hz⟩ := h N
    exact hN m hm hd hz

end IMark.Long.Rank.Phase14
