import IMark.Research.Tracks

/-!
# Reading one common offset on a multiplicative grid

For the first game, a loss at 18*x forces a loss at 6*d*x+7 for one
of d = 2,3,4,6,12. For the second game a loss at a positive multiple
of six forces a win seven places later.
-/

namespace IMark.Long.SevenGrid

open Tracks

variable {x t : Nat}

abbrev Z (x : Nat) := value 1 4 x = 0

private theorem across (d : 6 ∣ x) (h : ¬ Z (x+7)) (e : ¬ Z (x+6)) : Z (x+3) := by
  apply Classical.byContradiction
  intro n
  rcases gate_cases (gate_of_ne (by decide) (by decide) (by omega) h
    (by rwa [show x+7-4=x+3 by omega]) (by rwa [show x+7-1=x+6 by omega]))
    with ⟨u,_⟩ | ⟨u,_⟩ <;> omega

private theorem next (d : 6 ∣ x) (h : ¬ Z (2*x+7)) (z : Z (x+3)) : Z (2*x+3) := by
  apply across (by omega) h
  intro u
  apply quotient_ne (d := 2) (.inl rfl) (by omega) _ z
  rwa [show 2*(x+3)=2*x+6 by omega]

/-- Two tripled neighbours and a missing +7 force a losing centre. -/
private theorem recover (d : 6 ∣ t) (pos : 0 < t)
    (a : Z (3*t+3)) (b : Z (6*t+3)) (h : ¬ Z (2*t+7)) : Z (2*t) := by
  have small : ¬ Z (t+1) := by
    apply quotient_ne (d := 3) (.inr rfl) (by omega)
    rwa [show 3*(t+1)=3*t+3 by omega]
  have big : ¬ Z (2*t+1) := by
    apply quotient_ne (d := 3) (.inr rfl) (by omega)
    rwa [show 3*(2*t+1)=6*t+3 by omega]
  apply Classical.byContradiction
  intro no
  have left : Z (2*t-3) := by
    apply Classical.byContradiction
    intro q
    rcases gate_cases (gate_of_ne (by decide) (by decide) (by omega) big
      (by rwa [show 2*t+1-4=2*t-3 by omega]) (by rwa [Nat.add_sub_cancel]))
      with ⟨u,_⟩|⟨u,_⟩ <;> omega
  have two : Z (2*t+2) := by
    apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
    refine ⟨?_,by rwa [show 2*t+2-1=2*t+1 by omega],?_⟩
    · rw [show 2*t+2-4=2*t-3+1 by omega]
      exact add_u_ne (by decide) left
    · intro g
      rcases gate_cases g with ⟨_,q⟩|⟨u,_⟩
      · apply small
        rwa [show t+1=(2*t+2)/2 by omega]
      · omega
  exact add_u_ne (by decide) two (across (by omega) h (add_v_ne (by decide) two))

theorem five (pos : 0 < x) (z : Z (18*x)) :
    Z (12*x+7) ∨ Z (18*x+7) ∨ Z (24*x+7) ∨ Z (36*x+7) ∨ Z (72*x+7) := by
  by_cases u : Z (12*x+7)
  · exact .inl u
  right
  by_cases v : Z (18*x+7)
  · exact .inl v
  right
  by_cases w : Z (24*x+7)
  · exact .inl w
  right
  by_cases b : Z (36*x+7)
  · exact .inl b
  right
  apply Classical.byContradiction
  intro c
  have d : 6 ∣ 18*x := by omega
  have h5 : Z (18*x+5) := by
    apply (real_step (by decide) (by decide) z).2.2.mpr
    intro g
    have := gate_dvd g
    omega
  have a3 := across d v (add_u_ne (by decide) h5)
  have b3 : Z (36*x+3) := by
    rw [show 36*x=2*(18*x) by omega] at b ⊢
    exact next d b a3
  have c3 : Z (72*x+3) := by
    rw [show 72*x=2*(36*x) by omega] at c ⊢
    exact next (by omega) c b3
  have p : Z (12*x) := by
    rw [show 12*x=2*(6*x) by omega] at u ⊢
    apply recover (by omega) (by omega) _ _ u
    · rwa [show 3*(6*x)=18*x by omega]
    · rwa [show 6*(6*x)=36*x by omega]
  have q : Z (24*x) := by
    rw [show 24*x=2*(12*x) by omega] at w ⊢
    apply recover (by omega) (by omega) _ _ w
    · rwa [show 3*(12*x)=36*x by omega]
    · rwa [show 6*(12*x)=72*x by omega]
  apply quotient_ne (d := 2) (.inl rfl) (by omega) _ p
  rwa [show 2*(12*x)=24*x by omega]

theorem second (d : 6 ∣ x) (z : value 2 3 x=0) : value 2 3 (x+7) ≠ 0 := by
  have h : value 2 3 (x+5)=0 := by
    apply (real_step (by decide) (by decide) z).2.2.mpr
    intro g
    have := gate_dvd g
    omega
  exact add_u_ne (by decide) h

end IMark.Long.SevenGrid
