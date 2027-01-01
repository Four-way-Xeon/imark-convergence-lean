import IMark.Research.ThirtyStepLocal

/-!
# Forced changes on the doubled interval

Every thirty consecutive choices of the lower base include a
prescribed trigger when the lower template is sparse. The comparison
above uses only shifts with both endpoints inside the doubled interval.
A lower word with both low score indicators thirty-periodic has at
least 58 such changes upstairs as soon as it spans 1775 heaps.
-/

namespace IMark.Long.ThirtyStep

open ThirtyPattern Matching Density

variable {u v a b q x N : Nat}

def pivot (u : Nat) := if u=1 then 6 else 11

private theorem trigger (g : Row u v) (shape : Shape u v a b q) (sparse : q < 5)
    (lo : a ≤ x) (hi : x+18 ≤ b) (rem : (x+6*q)%30 = pivot u) :
    ∃ t, t ≤ 6 ∧ Change u v (2*x+t) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have p : Trigger14 x := by
      change (x+6*q)%30 = 6 at rem
      unfold Trigger14
      refine ⟨by omega,?_,?_,?_,?_,?_⟩
      all_goals
        unfold Z₁
        rw [shape _ (by omega) (by omega),pattern,ite_eq_left sparse,ite_eq_left rfl,
          Nat.add_right_comm x _ (6*q),Nat.add_mod (x+6*q),rem]
        decide
    rcases p.change with h|h|h|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    exact ⟨4,by decide,h⟩
  have p : Trigger23 x := by
    change (x+6*q)%30 = 11 at rem
    refine ⟨by omega,?_,?_,?_⟩
    · unfold Z₂
      rw [shape _ lo (by omega),pattern,ite_eq_left sparse,ite_eq_right (by decide : ¬(2:Nat)=1),rem]
      decide
    all_goals
      unfold Z₂
      rw [shape _ (by omega) (by omega),pattern,ite_eq_left sparse,
        ite_eq_right (by decide : ¬(2:Nat)=1),Nat.add_right_comm x _ (6*q),
        Nat.add_mod (x+6*q),rem]
      decide
  rcases p.change with h|h|h
  · exact ⟨0,by decide,h⟩
  · exact ⟨1,by decide,h⟩
  exact ⟨6,by decide,h⟩

/-- The same phase x works for all N disjoint tests. -/
theorem lattice (g : Row u v) (shape : Shape u v a b q) (sparse : q < 5)
    (span : a+30*N+17 ≤ b) :
    ∃ x, a ≤ x ∧ x ≤ a+29 ∧ ∀ j, j < N → ∃ t, t ≤ 6 ∧
      Change u v (2*x+60*j+t) := by
  let x := a+(pivot u+30-(a+6*q)%30)%30
  have small : pivot u < 30 := by unfold pivot; split <;> decide
  have lo : a ≤ x := by unfold x;omega
  have hi : x ≤ a+29 := by unfold x;omega
  have eq : (x+6*q)%30=pivot u := by unfold x;omega
  refine ⟨x,lo,hi,fun j lt => ?_⟩
  obtain ⟨t,bound,hit⟩ := trigger g shape sparse (by omega : a ≤ x+30*j) (by omega) (by omega)
  exact ⟨t,bound,by rwa [show 2*x+60*j=2*(x+30*j) by omega]⟩

private theorem collect (f : Nat → Nat) (lo : a ≤ x) (hi : x+60*N ≤ a+b+53)
    (hit : ∀ j, j < N → ∃ t, t ≤ 6 ∧ f (x+60*j+t)=1) : N ≤ total f a b := by
  induction N generalizing b with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    obtain ⟨t,le,one⟩ := hit N (by omega)
    let w := x+60*N+t-a
    have eq : a+w=x+60*N+t := by unfold w;omega
    have small : w < b := by omega
    have earlier := ih (b := w) (by omega) (fun j lt => hit _ (by omega))
    rw [show b=w+(b-w-1+1) by omega,total_add,total,eq,one]
    omega

/-- The upper endpoints tested are in [2a,2b], with shift thirty. -/
theorem defects (g : Row u v) (shape : Shape u v a b q) (sparse : q < 5)
    (span : a+30*N+17 ≤ b) :
    N ≤ total (defect u v 30) (2*a) (2*(b-a)-29) := by
  obtain ⟨x,lo,hi,hit⟩ := lattice g shape sparse span
  apply collect _ (by omega : 2*a ≤ 2*x) (by omega)
  intro j lt
  obtain ⟨t,le,ch⟩ := hit j lt
  exact ⟨t,le,by rw [defect,ite_eq_right ch]⟩

theorem doubled_changes (g : Row u v) (h : Segment u v a b 30)
    (one : Level u v a b 30 1) (span : a+1774 ≤ b) :
    (b-a-17)/30 ≤ total (defect u v 30) (2*a) (2*(b-a)-29) := by
  obtain ⟨q,small,shape⟩ := ThirtyPattern.low g h one span
  exact defects g shape small (by omega)

theorem at_least_58 (g : Row u v) (h : Segment u v a b 30)
    (one : Level u v a b 30 1) (span : a+1774 ≤ b) :
    58 ≤ total (defect u v 30) (2*a) (2*(b-a)-29) :=
  Nat.le_trans (by omega) (doubled_changes g h one span)

end IMark.Long.ThirtyStep
