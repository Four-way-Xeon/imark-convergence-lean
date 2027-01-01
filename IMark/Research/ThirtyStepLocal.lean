import IMark.Research.ThirtyStep

/-!
# A local obstruction to repetition after doubling

A configuration of five losing heaps in the first game, or three
in the second, forces at least one explicitly located change of
outcome under a shift of thirty. These local tests use only the
actual move rules. No periodicity is assumed at either scale.
-/

namespace IMark.Long.ThirtyStep

open Tracks

abbrev Z₁ (x : Nat) := value 1 4 x = 0
abbrev Z₂ (x : Nat) := value 2 3 x = 0

def Trigger14 (x : Nat) := x%3=0 ∧ Z₁ (x+1) ∧ Z₁ (x+7) ∧ Z₁ (x+9) ∧
  Z₁ (x+14) ∧ Z₁ (x+17)

def Trigger23 (x : Nat) := x%3=2 ∧ Z₂ x ∧ Z₂ (x+14) ∧ Z₂ (x+18)

def Change (u v x : Nat) := ¬ (value u v x = 0 ↔ value u v (x+30) = 0)

variable {x n : Nat}

private theorem gate14 (h : 4 ≤ n) (off : 2 ∣ n → ¬Z₁ (n/2)) (z : ¬Z₁ n)
    (a : ¬Z₁ (n-1)) (b : ¬Z₁ (n-4)) : 3 ∣ n ∧ Z₁ (n/3) :=
  (gate_cases (gate_of_ne (by decide) (by decide) h z b a)).resolve_left
    (fun bad => off bad.1 bad.2)

private theorem force14 (h : 4 ≤ n) (off : 2 ∣ n → ¬Z₁ (n/2)) (other : ¬3 ∣ n) :
    Z₁ n ∨ Z₁ (n-1) ∨ Z₁ (n-4) := by
  by_cases hit : Z₁ n
  · exact .inl hit
  by_cases a : Z₁ (n-1)
  · exact .inr (.inl a)
  exact .inr (.inr (Classical.byContradiction fun b => other (gate14 h off hit a b).1))

private theorem force23 (h : 3 ≤ n) (off : 2 ∣ n → ¬Z₂ (n/2)) (other : ¬3 ∣ n) :
    Z₂ n ∨ Z₂ (n-2) ∨ Z₂ (n-3) := by
  by_cases hit : Z₂ n
  · exact .inl hit
  by_cases a : Z₂ (n-2)
  · exact .inr (.inl a)
  refine .inr (.inr (Classical.byContradiction fun b => ?_))
  rcases gate_cases (gate_of_ne (by decide) (by decide) h hit b a) with ⟨d,z⟩|⟨d,_⟩
  · exact off d z
  exact other d

theorem Trigger23.change (h : Trigger23 x) :
    Change 2 3 (2*x) ∨ Change 2 3 (2*x+1) ∨ Change 2 3 (2*x+6) := by
  obtain ⟨r,a,b,c⟩ := h
  by_cases e : Z₂ (2*x) ↔ Z₂ (2*x+30)
  · by_cases f : Z₂ (2*x+1) ↔ Z₂ (2*x+31)
    · have no30 : ¬Z₂ (2*x+30) := fun hit => quotient_ne (.inl rfl) (by omega) (e.mpr hit) a
      have no28 : ¬Z₂ (2*x+28) := by
        rw [show 2*x+28=2*(x+14) by omega]
        exact fun z => quotient_ne (.inl rfl) (by omega) z b
      have yes27 : Z₂ (2*x+27) := by
        have t := force23 (by omega : 3 ≤ 2*x+30) (fun _ => by
          rw [show (2*x+30)/2=x+18-3 by omega]
          exact sub_v_ne (by decide) (by omega) c) (by omega)
        rw [show 2*x+30-2=2*x+28 by omega,show 2*x+30-3=2*x+27 by omega] at t
        exact (t.resolve_left no30).resolve_left no28
      have yes1 : Z₂ (2*x+1) := by
        have t := force23 (by omega : 3 ≤ 2*x+31) (by omega) (by omega)
        rw [show 2*x+31-2=2*x+27+2 by omega,show 2*x+31-3=2*x+28 by omega] at t
        exact f.mpr (t.resolve_right fun hits =>
          no28 (hits.resolve_left (add_u_ne (by decide) yes27)))
      have yes6 : Z₂ (2*x+6) := by
        have t := force23 (by omega : 3 ≤ 2*x+6) (fun _ => by
          rw [show (2*x+6)/2=x+3 by omega]
          exact add_v_ne (by decide) a) (by omega)
        rw [show 2*x+6-2=2*x+1+3 by omega,show 2*x+6-3=2*x+1+2 by omega] at t
        exact t.resolve_right fun hits => add_u_ne (by decide) yes1
          (hits.resolve_left (add_v_ne (by decide) yes1))
      refine .inr (.inr (fun same => ?_))
      apply quotient_ne (.inl rfl) (by omega) _ c
      rw [show 2*(x+18)=2*x+6+30 by omega]
      exact same.mp yes6
    exact .inr (.inl f)
  exact .inl e

theorem Trigger14.change (h : Trigger14 x) :
    Change 1 4 (2*x) ∨ Change 1 4 (2*x+2) ∨
    Change 1 4 (2*x+3) ∨ Change 1 4 (2*x+4) := by
  obtain ⟨r,a,b,c,d,e⟩ := h
  apply Classical.byContradiction
  intro no
  have same0 : Z₁ (2*x) ↔ Z₁ (2*x+30) := Classical.byContradiction fun h => no (.inl h)
  have same2 : Z₁ (2*x+2) ↔ Z₁ (2*x+32) :=
    Classical.byContradiction fun h => no (.inr (.inl h))
  have same3 : Z₁ (2*x+3) ↔ Z₁ (2*x+33) :=
    Classical.byContradiction fun h => no (.inr (.inr (.inl h)))
  have same4 : Z₁ (2*x+4) ↔ Z₁ (2*x+34) :=
    Classical.byContradiction fun h => no (.inr (.inr (.inr h)))
  have no2 : ¬Z₁ (2*x+2) := by
    rw [show 2*x+2=2*(x+1) by omega]
    exact fun z => quotient_ne (.inl rfl) (by omega) z a
  have no28 : ¬Z₁ (2*x+28) := by
    rw [show 2*x+28=2*(x+14) by omega]
    exact fun z => quotient_ne (.inl rfl) (by omega) z d
  have no18 : ¬Z₁ (2*x+18) := by
    rw [show 2*x+18=2*(x+9) by omega]
    exact fun z => quotient_ne (.inl rfl) (by omega) z c
  have no34 : ¬Z₁ (2*x+34) := by
    rw [show 2*x+34=2*(x+17) by omega]
    exact fun z => quotient_ne (.inl rfl) (by omega) z e
  have yes31 : Z₁ (2*x+31) := by
    have t := force14 (by omega : 4 ≤ 2*x+32) (fun _ => by
      rw [show (2*x+32)/2=x+17-1 by omega]
      exact sub_u_ne (by decide) (by omega) e) (by omega)
    rw [show 2*x+32-1=2*x+31 by omega,show 2*x+32-4=2*x+28 by omega] at t
    exact (t.resolve_left fun z => no2 (same2.mpr z)).resolve_right no28
  have no30 : ¬Z₁ (2*x+30) := by
    rw [show 2*x+30=2*x+31-1 by omega]
    exact sub_u_ne (by decide) (by omega) yes31
  have yes33 : Z₁ (2*x+33) := by
    have t := force14 (by omega : 4 ≤ 2*x+4) (fun _ => by
      rw [show (2*x+4)/2=x+1+1 by omega]
      exact add_u_ne (by decide) a) (by omega)
    rw [show 2*x+4-1=2*x+3 by omega,show 2*x+4-4=2*x by omega] at t
    exact same3.mp ((t.resolve_left fun z => no34 (same4.mp z)).resolve_right
      fun z => no30 (same0.mp z))
  have yes25 : Z₁ (2*x+25) := by
    have t := force14 (by omega : 4 ≤ 2*x+29) (by omega) (by omega)
    rw [show 2*x+29=2*x+33-4 by omega,show 2*x+33-4-1=2*x+28 by omega,
      show 2*x+33-4-4=2*x+25 by omega] at t
    exact (t.resolve_left (sub_v_ne (by decide) (by omega) yes33)).resolve_left no28
  have yes22 : Z₁ (2*x+22) := by
    have t := force14 (by omega : 4 ≤ 2*x+22) (fun _ => by
      rw [show (2*x+22)/2=x+7+4 by omega]
      exact add_v_ne (by decide) b) (by omega)
    rw [show 2*x+22-1=2*x+25-4 by omega,show 2*x+22-4=2*x+18 by omega] at t
    exact t.resolve_right fun hits => no18
      (hits.resolve_left (sub_v_ne (by decide) (by omega) yes25))
  have third27 := (gate14 (by omega : 4 ≤ 2*x+27) (by omega)
    (by rw [show 2*x+27=2*x+31-4 by omega];exact sub_v_ne (by decide) (by omega) yes31)
    (by rw [show 2*x+27-1=2*x+25+1 by omega];exact add_u_ne (by decide) yes25)
    (by rw [show 2*x+27-4=2*x+22+1 by omega];exact add_u_ne (by decide) yes22)).2
  have third30 := (gate14 (by omega : 4 ≤ 2*x+30) (fun _ => by
      rw [show (2*x+30)/2=x+14+1 by omega]
      exact add_u_ne (by decide) d)
    no30
    (by rw [show 2*x+30-1=2*x+33-4 by omega];exact sub_v_ne (by decide) (by omega) yes33)
    (by rw [show 2*x+30-4=2*x+25+1 by omega];exact add_u_ne (by decide) yes25)).2
  rw [show (2*x+30)/3=(2*x+27)/3+1 by omega] at third30
  exact add_u_ne (by decide) third27 third30

end IMark.Long.ThirtyStep
