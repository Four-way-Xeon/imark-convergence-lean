import IMark.Research.Cascade23Seed

/-!
# A finite choice between a dyadic predecessor and separated hits

After 2K+2 ternary levels starting from the paired configuration,
a complete interval of 3^(2K+1)+1 centres is losing. This contradicts
the empty interval from the assumed failure of the second alternative.
All the widths and all the scale factors fit inside 3^(480k).
-/

namespace IMark.Long.Cascade

namespace Finite23

open PairedSpread23

variable {H K n k j i : Nat}

namespace Seed

variable (p : Seed H K)
include p

theorem front (hi : j ≤ 2*K+1) : Front (axis H j) (3^j) := by
  induction j with
  | zero =>
    apply (p.layout 0 hi).front
    · rw [show axis H 0/3-1=5*H+29 by unfold axis;omega]
      exact p.at29
    intro i lo up
    rw [Nat.pow_zero] at up
    omega
  | succ j ih =>
    have old := ih (by omega)
    apply (p.layout (j+1) hi).front
    · rw [axis_step,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      exact old.left
    intro i lo up
    rw [axis_step,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    rw [Nat.pow_succ] at up
    exact old.ordinary _ lo (by omega)

theorem advance (hi : j ≤ 2*K) (old : Off (axis H j) (3^j)) :
    On (axis H (j+1)) (3^(j+1)) := by
  apply (p.front (by omega)).on
  · rw [axis_step,show 2*(3*axis H j)/3=2*axis H j by omega]
    exact old.1
  intro i h
  rw [axis_step,show 2*(3*axis H j)/3=2*axis H j by omega]
  rw [Nat.pow_succ] at h
  exact old.2 _ (by omega)

theorem even (hj : j ≤ K) : Off (axis H (2*j)) (3^(2*j)) := by
  induction j with
  | zero =>
    apply (p.front (by omega)).off
    · rw [show 2*axis H (2*0)/3-1=2*(5*H)+59 by unfold axis;omega]
      exact p.at59
    rw [show 2*axis H (2*0)/3=2*(5*H)+60 by unfold axis;omega]
    exact p.at60
  | succ j ih =>
    have on := p.advance (by omega : 2*j ≤ 2*K) (ih (by omega))
    rw [Nat.mul_succ,show 2*j+2=2*j+1+1 by omega]
    apply (p.front (by omega)).off
    · rw [axis_step,show 2*(3*axis H (2*j+1))/3=2*axis H (2*j+1) by omega]
      exact on.1
    rw [axis_step,show 2*(3*axis H (2*j+1))/3=2*axis H (2*j+1) by omega]
    exact on.2 0 (Nat.zero_le _)

theorem spread (hi : i ≤ 3^(2*K+1)) : P ((2*H+12)*3^(2*K+2)+i) := by
  have on := p.advance (Nat.le_refl _) (p.even (Nat.le_refl _))
  have a := on.2 i hi
  have e : 2*axis H (2*K+1)=5*((2*H+12)*3^(2*K+2)) := by
    unfold axis
    rw [← Nat.mul_assoc,← Nat.mul_assoc]
    rw [show 2*(5*H+30)=5*(2*H+12) by omega]
  rw [e,← Nat.mul_add] at a
  exact a

end Seed

theorem Scope.impossible (s : Scope n k K) : False := by
  obtain ⟨H,rows,close⟩ := s.rows
  obtain ⟨t,lo,hi,p⟩ := rows.start
  let j := t+(2*K+2)
  let h := 3*K-j
  let x := (2*(H*3^t)+12)*3^(2*K+2)
  have large := s.height
  have span_small := s.spare
  have top : j ≤ 3*K := by unfold j;omega
  have near : Near (H*3^j) (n/3^h) (4*span k) := close j top
  have eq : x = 2*(H*3^j)+12*3^(2*K+2) := by
    unfold x j
    rw [Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc H,← Nat.pow_add]
  have upper : Near x (2*(n/3^h)) (3^(4*K)) := by
    have a := power (by omega : K ≤ 3*K)
    have b := power (by omega : 2*K+2 ≤ 3*K)
    have c : 1000000*3^(3*K) ≤ 3^(4*K) := by
      simpa only [show K+3*K=4*K by omega] using expand s.height (3*K)
    unfold Near at *
    omega
  obtain ⟨y,a,b,no⟩ := s.gap 2 (.inr rfl) h (by unfold h;omega) x upper
  have more := power (by omega : K ≤ 2*K+1)
  have hit : P (x+(y-x)) := p.spread (by omega)
  rw [Nat.add_sub_of_le a] at hit
  exact no y (Nat.le_refl _) (by omega) hit

theorem choice (pn : P n) (hk : 1 ≤ k) (high : 40 ≤ K)
    (room : 100*span k ≤ 3^K) (hn : 3^(12*K) ≤ n) :
    Back P n (3^(12*K)) ∨ Crowd P n k (3^(12*K)) := by
  by_cases back : Back P n (3^(12*K))
  · exact .inl back
  right
  exact Classical.byContradiction fun no => (scope pn hk high room hn back no).impossible

end Finite23

theorem concrete23 : Branch (Mantissa.center 2 3) 480 := by
  intro n k hk hn pn
  rw [show 480*k=12*(40*k) by omega] at hn ⊢
  exact Finite23.choice pn hk (by omega) (Finite23.allowance hk) hn

theorem branch23 : ∃ C, 0 < C ∧ Branch (Mantissa.center 2 3) C :=
  ⟨480,by decide,concrete23⟩

end IMark.Long.Cascade
