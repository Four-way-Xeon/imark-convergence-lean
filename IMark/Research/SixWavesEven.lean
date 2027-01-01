import IMark.Research.SixWavesFamily
import IMark.Research.OddRank

/-!
# Even powers have no positive even zero in the top row

The layer directly below A = 3^(j+1) now has odd order j.
It prevents top zeros at 2 and 10. The true zero at 3 prevents
4 and 6. Every other positive even index has an odd predecessor
above 5 that is prime to three, closing a strong induction.
-/

namespace IMark.Long.SixWaves

open Tracks ThirdLayers ThirdTail OddPulse

variable {A j n m : Nat}

structure Square (A j : Nat) : Prop where
  eq : A = 3^(j+1)
  odd : ¬2 ∣ j

theorem Square.pos (p : Square A j) : 0 < A := by rw [p.eq]; exact Nat.pow_pos (by decide)
theorem Square.oddA (p : Square A j) : A%2 = 1 := by rw [p.eq]; exact pow_odd _
theorem Square.third (p : Square A j) : 3 ∣ A := by
  rw [p.eq,Nat.pow_succ']
  exact Nat.dvd_mul_right _ _

theorem Square.cone (p : Square A j) : Cone A (5*A) := by
  have := p.pos
  have := p.third
  exact ⟨p.pos,by omega,p.oddA,by omega,p.third,by omega⟩

theorem Square.odds (p : Square A j) (h : ¬2 ∣ n) : ¬2 ∣ A*n := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,p.oddA]
  omega

private theorem prev (p : Square A j) : ExactThird.Odd A (5*A) j :=
  (ExactThird.layers p.cone (j := j) (by rw [← p.eq];exact Nat.dvd_refl _)
    (by rw [← p.eq];exact Nat.dvd_mul_left _ _)).2 p.odd

private theorem blocked_two (p : Square A j) (unit : ¬3 ∣ n) (two : n%4 = 2) :
    ¬Scaled A n := by
  have q : A*n/3 = 3^j*n := by
    rw [p.eq,Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
  have e : Exact j (A*n/3) := by rw [q]; exact exact_mul unit
  have r : (A*n/3)%4 = 2 := by
    rw [q,Nat.mul_mod,two]
    have := pow_odd j
    have : 3^j%4 = 1 ∨ 3^j%4 = 3 := by omega
    rcases this with k|k <;> rw [k] <;> decide
  have z := (prev p _ e).2 (by omega) (by omega)
  have d := Nat.dvd_mul_right_of_dvd p.third n
  intro w
  exact quotient_ne (.inr rfl) (by omega)
    (by unfold Scaled at w; rwa [show 3*(A*n/3) = A*n by omega]) z

theorem Square.free (p : Square A j) (odd : ¬2 ∣ n) (unit : ¬3 ∣ n) :
    0 ∉ divValues A (5*A) (A*n) := by
  intro gate
  rcases gate_cases gate with ⟨d,_⟩|⟨d,z⟩
  · exact p.odds odd d
  have e : Exact j (A*n/3) := by
    rw [p.eq,Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact exact_mul unit
  exact (prev p _ e).1 (by have := p.odds odd; omega) z

private theorem three (p : Square A j) : Scaled A 3 := by
  have pos := p.pos
  have origin : value A (5*A) 0 = 0 := by
    rw [value_eq,mex_eq_zero_iff]
    simp [moves,IMark.moves,divisions,show A ≠ 0 by omega,show 5*A ≠ 0 by omega]
  have one : value A (5*A) A ≠ 0 := by simpa using add_u_ne pos origin
  have two := blocked_two p (n := 2) (by decide) (by decide)
  have free : 0 ∉ divValues A (5*A) (A*3) := by
    intro gate
    rcases gate_cases gate with ⟨d,_⟩|⟨d,z⟩
    · exact p.odds (by decide : ¬2 ∣ 3) d
    exact one (by rwa [show A*3/3=A by omega] at z)
  unfold Scaled at *
  unfold divValues at free
  rw [value_eq,mex_eq_zero_iff]
  simp [moves,IMark.moves,pos,show ¬5*A ≤ A*3 by omega,show A ≤ A*3 by omega,
    show A*3-A=A*2 by omega,Ne.symm (show value A (5*A) (A*2) ≠ 0 from two),free]

theorem scaled_zero_iff (pos : 0 < A) (hn : 5 ≤ n) :
    Scaled A n ↔ ¬Scaled A (n-1) ∧ ¬Scaled A (n-5) ∧ 0 ∉ divValues A (5*A) (A*n) := by
  have big : 5*A ≤ A*n := by rw [Nat.mul_comm 5]; exact Nat.mul_le_mul_left _ hn
  unfold Scaled
  rw [real_zero_iff pos (by omega) big,Nat.mul_sub_left_distrib,Nat.mul_one,
    Nat.mul_sub_left_distrib,Nat.mul_comm A 5]
  exact and_left_comm

theorem Square.no_even (p : Square A j) (pos : 0 < n) (even : 2 ∣ n) : ¬Scaled A n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n=2 ∨ n=4 ∨ n=6 ∨ n=10
    · rcases small with rfl|rfl|rfl|rfl
      · exact blocked_two p (by decide) (by decide)
      · have z := three p
        exact fun bad => add_u_ne p.pos (show value A (5*A) (A*3) = 0 from z)
          (by rw [show A*3+A=A*4 by omega];exact bad)
      · exact fun bad => quotient_ne (.inl rfl) (show 0 < A*3 by have := p.pos; omega)
          (by rw [show 2*(A*3)=A*6 by omega];exact bad) (three p)
      exact blocked_two p (by decide) (by decide)
    intro z
    have win := (scaled_zero_iff p.pos (by omega)).mp z
    have choose : ∃ m, (m = n-1 ∨ m = n-5) ∧ 5 < m ∧ ¬3 ∣ m := by
      by_cases d : 3 ∣ n-1
      · exact ⟨n-5,.inr rfl,by omega,by omega⟩
      exact ⟨n-1,.inl rfl,by omega,d⟩
    obtain ⟨m,e,large,unit⟩ := choose
    have lose : Scaled A m := (scaled_zero_iff p.pos (by omega)).mpr
      ⟨ih _ (by omega) (by omega) (by omega),ih _ (by omega) (by omega) (by omega),
        p.free (by omega) unit⟩
    rcases e with e|e
    · exact win.1 (e ▸ lose)
    exact win.2.1 (e ▸ lose)

theorem Square.open_zero (p : Square A j) (large : 54 ≤ n) (op : Open n) : Scaled A n := by
  obtain ⟨odd,lev⟩ := op
  apply (scaled_zero_iff p.pos (by omega)).mpr
  refine ⟨p.no_even (by omega) (by omega),p.no_even (by omega) (by omega),?_⟩
  rcases lev with unit|⟨nine,high⟩
  · exact p.free odd unit
  intro gate
  rcases gate_cases gate with ⟨d,_⟩|⟨d,z⟩
  · exact p.odds odd d
  have small : Scaled A (n/9) :=
    (scaled_zero_iff p.pos (by omega)).mpr
      ⟨p.no_even (by omega) (by omega),p.no_even (by omega) (by omega),
        p.free (by omega) (by omega)⟩
  have eq : A*n/3 = 3*(A*(n/9)) := by
    rw [Nat.mul_div_assoc _ (by omega : 3 ∣ n),Nat.mul_left_comm 3 A,
      show 3*(n/9)=n/3 by omega]
  rw [eq] at z
  exact quotient_ne (.inr rfl) (Nat.mul_pos p.pos (by omega)) z small

theorem Square.shut_gate (p : Square A j) (large : 108 ≤ n) (sh : Shut n) :
    0 ∈ divValues A (5*A) (A*n) := by
  have op : Open (n/2) := by
    unfold Open Shut Level at *
    omega
  exact List.mem_map.mpr ⟨A*(n/2),mem_divisions.mpr
    ⟨2,by decide,by decide,Nat.mul_pos p.pos (by omega),
      Nat.dvd_mul_left_of_dvd sh.1 _,Nat.mul_div_assoc _ sh.1⟩,
    p.open_zero (by omega) op⟩

end IMark.Long.SixWaves
