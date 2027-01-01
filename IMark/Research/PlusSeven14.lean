import IMark.Research.SixStep14

/-!
# Four alternatives in a single residue class

A true loss at x divisible by six forces a true loss at x+7, 2x+7,
3x+7 or 6x+37. The last branch also has a new loss at 6x+30.
In particular for x=30m all four samples lie in the same column.
-/

namespace IMark.Long.PlusSeven14

open Tracks

abbrev Z (x : Nat) := value 1 4 x = 0

variable {x t : Nat}

private theorem one (h : Z x) : ¬ Z (x+1) := add_u_ne (by decide) h
private theorem four (h : Z x) : ¬ Z (x+4) := add_v_ne (by decide) h

private theorem mul2 (pos : 0 < x) (h : Z x) (e : t=2*x) : ¬ Z t := by
  subst t
  exact fun z => quotient_ne (.inl rfl) pos z h

private theorem mul3 (pos : 0 < x) (h : Z x) (e : t=3*x) : ¬ Z t := by
  subst t
  exact fun z => quotient_ne (.inr rfl) pos z h

private theorem odd (d : 6 ∣ x) (i : Nat) (l : 4 ≤ i)
    (m : i%6 = 1 ∨ i%6 = 5) (a : ¬ Z (x+(i-4))) (b : ¬ Z (x+(i-1))) : Z (x+i) := by
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨by rwa [show x+i-4=x+(i-4) by omega],by rwa [show x+i-1=x+(i-1) by omega],?_⟩
  intro g
  have := gate_dvd g
  omega

private theorem split7 (d : 6 ∣ x) (h : ¬ Z (x+7)) : Z (x+3) ∨ Z (x+6) := by
  by_cases a : Z (x+3)
  · exact .inl a
  exact .inr (Classical.byContradiction fun b => h (odd d 7 (by decide) (by decide) a b))

private theorem emit (a : Z (6*x+25) ∨ Z (3*x+13) ∧ Z (6*x+23))
    (b : ¬ Z (3*x+15)) (c : ¬ Z (2*x+10)) : Z (6*x+30) := by
  have h := SixStep14.actual (t := x+5) (by omega)
  rw [show 6*(x+5)=6*x+30 by omega,show 3*(x+5)=3*x+15 by omega,
    show 2*(x+5)=2*x+10 by omega,show 6*x+30-5=6*x+25 by omega,
    show 3*x+15-2=3*x+13 by omega,show 6*x+30-7=6*x+23 by omega] at h
  exact h.mpr ⟨b,c,a⟩

/-- A missing +7 at the doubled base specifies four losses there. -/
private theorem doubled (d : 6 ∣ x) (pos : 0 < x) (z : Z x)
    (a3 : Z (x+3)) (b7 : ¬ Z (2*x+7)) (b10 : ¬ Z (2*x+10)) :
    Z (2*x+1) ∧ Z (2*x+3) ∧ Z (2*x+8) ∧ Z (2*x+11) := by
  have d2 : 6 ∣ 2*x := by omega
  have b6 : ¬ Z (2*x+6) := mul2 (by omega) a3 (by omega)
  have b3 := (split7 d2 b7).resolve_right b6
  have b4 := one b3
  have b2 : ¬ Z (2*x+2) := by
    intro w
    exact one w b3
  have b1 : Z (2*x+1) := by
    apply Classical.byContradiction
    intro no
    have m : Z (2*x-3) := by
      apply Classical.byContradiction
      intro e
      rcases gate_cases (gate_of_ne (by decide) (by decide) (by omega) no
        (by rwa [show 2*x+1-4=2*x-3 by omega])
        (by rw [Nat.add_sub_cancel]; exact mul2 pos z rfl)) with ⟨l,_⟩|⟨l,_⟩ <;> omega
    have v : ¬ Z (2*x+2-4) := by
      rw [show 2*x+2-4=2*x-3+1 by omega]
      exact one m
    rcases gate_cases (gate_of_ne (by decide) (by decide) (by omega) b2 v
      (by rwa [show 2*x+2-1=2*x+1 by omega])) with ⟨_,e⟩|⟨l,_⟩
    · apply one z
      rwa [show x+1=(2*x+2)/2 by omega]
    · omega
  refine ⟨b1,b3,?_,odd d2 11 (by decide) (by decide) b7 b10⟩
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨by rwa [show 2*x+8-4=2*x+4 by omega],by rwa [show 2*x+8-1=2*x+7 by omega],?_⟩
  intro g
  rcases gate_cases g with ⟨_,w⟩|⟨l,_⟩
  · apply four z
    rwa [show x+4=(2*x+8)/2 by omega]
  · omega

private theorem plus5 (a : Z (6*x+7)) (b : ¬ Z (3*x+6))
    (c : ¬ Z (2*x+4)) : Z (6*x+12) := by
  have f := (real_step (by decide) (by decide) a).2.2
  rw [show 6*x+7+(1+4)=6*x+12 by omega] at f
  apply f.mpr
  intro g
  rcases gate_cases g with ⟨_,q⟩|⟨_,q⟩
  · apply b
    rwa [show 3*x+6=(6*x+12)/2 by omega]
  · apply c
    rwa [show 2*x+4=(6*x+12)/3 by omega]

/-- When all three marks at +7 are missing, the two histories used
by the six-step formula at 6*x+30 cannot both fail. -/
private theorem alternatives (d : 6 ∣ x) (a3 : Z (x+3))
    (b1 : Z (2*x+1)) (b3 : Z (2*x+3)) (c7 : ¬ Z (3*x+7)) (d24 : ¬ Z (6*x+24)) :
    Z (6*x+25) ∨ Z (3*x+13) ∧ Z (6*x+23) := by
  have d6 : 6 ∣ 6*x := by omega
  by_cases e : Z (6*x+21)
  · right
    have d17 : ¬ Z (6*x+17) := fun q => four q e
    have c6 : Z (3*x+6) := by
      apply Classical.byContradiction
      intro no
      have c3 := (split7 (by omega : 6 ∣ 3*x) c7).resolve_right no
      have d3 : ¬ Z (6*x+3) := mul3 (by omega) b1 (by omega)
      have d6off : ¬ Z (6*x+6) := mul2 (by omega) c3 (by omega)
      have d7 := odd d6 7 (by decide) (by decide) d3 d6off
      have d12 := plus5 d7 no (one b3)
      exact d17 (odd d6 17 (by decide) (by decide) (one d12) (four d12))
    have d3 : 6 ∣ 3*x := by omega
    have c9 : ¬ Z (3*x+9) := mul3 (by omega) a3 (by omega)
    have c11 := odd d3 11 (by decide) (by decide) c7 (four c6)
    have c13 := odd d3 13 (by decide) (by decide) c9 (one c11)
    have d9 : ¬ Z (6*x+9) := mul3 (by omega) b3 (by omega)
    have d12 : ¬ Z (6*x+12) := mul2 (by omega) c6 (by omega)
    have d13 := odd d6 13 (by decide) (by decide) d9 d12
    have d18 : Z (6*x+18) := by
      have f := (real_step (by decide) (by decide) d13).2.2
      apply f.mpr
      intro g
      rcases gate_cases g with ⟨_,q⟩|⟨_,q⟩
      · apply c9
        rwa [show 3*x+9=(6*x+13+(1+4))/2 by omega]
      · apply mul2 (by omega) a3 (t := (6*x+13+(1+4))/3) (by omega)
        exact q
    exact ⟨c13,odd d6 23 (by decide) (by decide) (one d18) (one e)⟩
  · exact .inl (odd d6 25 (by decide) (by decide) e d24)

/-- All four candidates have the form 30*n+7 when 30 divides x. -/
theorem cover (d : 6 ∣ x) (pos : 0 < x) (z : Z x) :
    Z (x+7) ∨ Z (2*x+7) ∨ Z (3*x+7) ∨ Z (6*x+30) ∧ Z (6*x+37) := by
  by_cases a7 : Z (x+7)
  · exact .inl a7
  right
  by_cases b7 : Z (2*x+7)
  · exact .inl b7
  right
  by_cases c7 : Z (3*x+7)
  · exact .inl c7
  right
  have a5 := odd d 5 (by decide) (by decide) (one z) (four z)
  have a3 := (split7 d a7).resolve_right (one a5)
  have b10 : ¬ Z (2*x+10) := mul2 (by omega) a5 (by omega)
  have c15 : ¬ Z (3*x+15) := mul3 (by omega) a5 (by omega)
  obtain ⟨b1,b3,b8,b11⟩ := doubled d pos z a3 b7 b10
  have d24 : ¬ Z (6*x+24) := mul3 (by omega) b8 (by omega)
  have d33 : ¬ Z (6*x+33) := mul3 (by omega) b11 (by omega)
  have d30 := emit (alternatives d a3 b1 b3 c7 d24) c15 b10
  have d6 : 6 ∣ 6*x := by omega
  have d35 := odd d6 35 (by decide) (by decide) (one d30) (four d30)
  exact ⟨d30,odd d6 37 (by decide) (by decide) d33 (one d35)⟩

end IMark.Long.PlusSeven14
