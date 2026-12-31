import IMark.Research.Transfer14FrontTrainBook14
import IMark.Research.Transfer14FrontTrainBook23
import IMark.Research.Transfer14FrontTrainModel
import IMark.Research.FiveTest

/-!
# Consecutive zero-valued multiples of five

In either starred game, each centre zero at index n ≥ 52 forces
a pair of consecutive centre zeros within four blocks of one of
n, ⌊n/2⌋, ⌊n/3⌋, ⌊n/4⌋ or ⌊n/6⌋. Thus the pointwise criterion can
be tested on consecutive pairs alone.
-/

namespace IMark.Long.Train

open Rank

variable {u v n : Nat}

/-- A zero-valued centre cannot be isolated on all five scales. -/
theorem nearby (g : Star u v) (hn : 52 ≤ n) (hp : value u v (5*n) = 0) :
    Nearby u v n := by
  apply Classical.byContradiction
  intro h
  let x : Model := ⟨u,v,n,g.pos.1,g.pos.2,hn,hp,h⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Game14.impossible x.models
  · exact Game23.impossible x.models

/-- An explicit range for the forced pair. -/
theorem interval (g : Star u v) (hn : 52 ≤ n) (hp : value u v (5*n) = 0) :
    ∃ m, n/6 ≤ m+4 ∧ m ≤ n+4 ∧ Double u v m := by
  obtain ⟨d,m,hd,hl,hr,h⟩ := nearby g hn hp
  refine ⟨m,?_,Nat.le_trans hl (Nat.add_le_add_right (Nat.div_le_self _ _) _),h⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl <;> omega

theorem pointwise_iff_double (g : Star u v) :
    Pointwise u v ↔ ∀ N, ∃ m, N ≤ m ∧ Double u v m := by
  rw [Stars.pointwise_iff_five g]
  constructor
  · intro h N
    obtain ⟨_,hl,⟨n,rfl⟩,hp⟩ := h (30*N+260)
    obtain ⟨m,hm,_,hd⟩ := interval g (by omega) hp
    exact ⟨m,by omega,hd⟩
  · intro h N
    obtain ⟨m,hm,hd⟩ := h N
    exact ⟨5*m,by omega,Nat.dvd_mul_right _ _,hd.1⟩

set_option maxRecDepth 2600 in
/-- A bounded search for a pair at or beyond N. The old single-centre
test is applied at the explicit later threshold 6·N+52. -/
theorem double_window (g : Star u v) (N : Nat) :
    (∃ m, N ≤ m ∧ Double u v m) ↔
      ∃ m, N ≤ m ∧ m ≤ Stars.horizon u (5*(6*N+52))/5+4 ∧ Double u v m := by
  constructor
  · rintro ⟨m,hm,hd⟩
    by_cases hl : 6*N+52 ≤ m
    · have step : ∃ x, 5*(6*N+52) ≤ x ∧ x ≤ Stars.horizon u (5*(6*N+52)) ∧
          5 ∣ x ∧ value u v x = 0 := by
        have start : ∃ x, 5*(6*N+52) ≤ x ∧ 5 ∣ x ∧ value u v x = 0 :=
          ⟨5*m,by omega,Nat.dvd_mul_right _ _,hd.1⟩
        rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (Predecessor.window14 _).mp start
        · exact (Predecessor.window23 _).mp start
      obtain ⟨_,lo,hi,⟨n,rfl⟩,hp⟩ := step
      obtain ⟨k,lk,hk,pair⟩ := interval g (by omega) hp
      exact ⟨k,by omega,by omega,pair⟩
    · exact ⟨m,hm,by unfold Stars.horizon; split <;> omega,hd⟩
  · rintro ⟨m,hm,_,hd⟩
    exact ⟨m,hm,hd⟩

end IMark.Long.Train
