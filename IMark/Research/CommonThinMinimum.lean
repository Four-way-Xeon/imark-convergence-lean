import IMark.Research.CommonThinCount

/-!
# Lower Banach density one fifth for common wins

The lower endpoint is attained on long intervals exactly when there
are arbitrarily long strings of gaps equal to five. In that case the
two prescribed guesses make arbitrarily long runs of simultaneous
mistakes at arbitrarily late starts.
-/

namespace IMark.Long.CommonThin

open SevenGrid SevenGrid.Left Density

variable {x L j : Nat}

/-- Integer formulation with arbitrarily long windows. -/
def Minimum : Prop :=
  ∀ k, 0 < k → ∀ M, ∃ A N, M ≤ N ∧ 5*wins A N ≤ N+N/k

private theorem exact_window (a : Win x) (p : Four (x+5)) : window x=1 := by
  have q := p.1
  unfold Three at q
  obtain ⟨n4,n3,n2⟩ := q
  have n1 := p.2
  rw [show x+5-4=x+1 by omega] at n1
  rw [show x+5-3=x+2 by omega] at n2
  rw [show x+5-2=x+3 by omega] at n3
  rw [show x+5-1=x+4 by omega] at n4
  simp only [expand,bit,ite_eq_left a,ite_eq_right n1,ite_eq_right n2,ite_eq_right n3,
    ite_eq_right n4]

theorem Band.drop (p : Band x L) (h : j ≤ L) : Band (x+5*j) (L-j) := by
  constructor
  · by_cases e : j=0
    · simpa [e] using p.1
    rw [show x+5*j=x+5*(j-1+1) by omega]
    exact (p.2 (j-1) (by omega)).right (by omega)
  · intro i l
    rw [show x+5*j+5*(i+1)=x+5*(i+j+1) by omega]
    exact p.2 _ (by omega)

theorem Band.exact (p : Band x L) : wins x (5*L)=L := by
  induction L generalizing x with
  | zero => simp [wins,total]
  | succ L ih =>
    have e : wins x 5=1 := exact_window p.1 (p.2 0 (by omega))
    have t : wins (x+5) (5*L)=L := ih (p.drop (j := 1) (by omega))
    unfold wins at *
    rw [show 5*(L+1)=5+5*L by omega,total_add,e,t]
    omega

theorem Minimum.band (h : Minimum) (L : Nat) : ∃ x, Band x L := by
  let D := 5*(L+1)
  have pos : 0 < D := by unfold D; omega
  obtain ⟨A,N,big,p⟩ := h (D*2) (by omega) (10*D+4)
  have many : 10 ≤ (N-4)/D := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have hi := Nat.div_le_div_right (c := D) (by unfold D at *;omega : N ≤ N-4+D)
  rw [Nat.add_div_right _ pos] at hi
  rw [← Nat.div_div_eq_div_mul] at p
  obtain ⟨x,_,_,b⟩ := band_of_count (A := A) (N := N) (L := L+1)
    (by change 5*wins A N < N-4+(N-4)/D; omega)
  exact ⟨x,b.restrict (by omega)⟩

theorem minimum_iff : Minimum ↔ ∀ L, ∃ x, Band x L := by
  refine ⟨Minimum.band,?_⟩
  intro h k _ M
  obtain ⟨x,b⟩ := h M
  exact ⟨x,5*M,by omega,by rw [b.exact]; exact Nat.le_add_right _ _⟩

/-- Every required duration and starting cutoff can be met at once. -/
theorem Minimum.late (h : Minimum) (R M : Nat) :
    ∃ a, M ≤ a ∧ Shared a R := by
  obtain ⟨x,b⟩ := h.band (R+9+M)
  have q := b.drop (j := M) (by omega)
  rw [Nat.add_sub_cancel] at q
  exact ⟨x+5*M+3,by omega,q.mistakes⟩

theorem Minimum.no_bound (h : Minimum) (c : Nat) :
    ¬ PaperBound 1 4 c ∧ ¬ PaperBound 2 3 c := by
  obtain ⟨_,_,p⟩ := h.late c 0
  exact ⟨fun q => by have := p.lower (.inl q);omega,fun q => by have := p.lower (.inr q);omega⟩

theorem of_joint {allowed : Nat → Prop} (h : JointWeight allowed) : Minimum := by
  apply minimum_iff.mpr
  intro L
  obtain ⟨x,_,_,p⟩ := h.words 0 (5*L) 0
  have w := p 0 0 (by decide) (by decide)
  simp only [GrowthSquare.place,Nat.pow_zero,Nat.one_mul] at w
  have off (m : Nat) (l : m ≤ 5*L) (n : ¬ 5 ∣ m) : ¬ Win (x+m) := by
    intro q
    by_cases d : m%5=1 ∨ m%5=4
    · exact q.1 ((w.1 m l).mpr d)
    · exact q.2 ((w.2 m l).mpr (by omega))
  have start : Win x := by
    exact ⟨fun z => (by decide : ¬(0%5=1 ∨ 0%5=4)) ((w.1 0 (by omega)).mp z),
      fun z => (by decide : ¬(0%5=2 ∨ 0%5=3)) ((w.2 0 (by omega)).mp z)⟩
  refine ⟨x,start,?_⟩
  intro j l
  have preceding (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 4) :
      ¬ Win (x+5*(j+1)-i) := by
    rw [show x+5*(j+1)-i=x+(5*(j+1)-i) by omega]
    exact off _ (by omega) (by omega)
  exact ⟨⟨preceding 1 (by decide) (by decide),preceding 2 (by decide) (by decide),
    preceding 3 (by decide) (by decide)⟩,preceding 4 (by decide) (by decide)⟩

end IMark.Long.CommonThin
