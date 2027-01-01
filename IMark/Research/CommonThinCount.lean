import IMark.Research.CommonThinBand

/-!
# A counting test on arbitrary intervals of the common winning bit

The excess of the sliding counts above one controls the length of
a run with exact five-step gaps. Counts use half-open intervals.
-/

namespace IMark.Long.CommonThin

open SevenGrid SevenGrid.Left Density

variable {A N L R x c : Nat}

private theorem shift (A N j : Nat) :
    total bit (A+j) N ≤ wins A (N+j) := by
  unfold wins
  rw [Nat.add_comm N j,total_add]
  omega

private theorem sum (A N : Nat) : total window A N =
    total bit A N + total bit (A+1) N + total bit (A+2) N +
    total bit (A+3) N + total bit (A+4) N := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    rw [total,expand,ih]
    simp only [total,Nat.add_assoc,Nat.reduceAdd]
    omega

private theorem weaken (A N d : Nat) : wins A N ≤ wins A (N+d) := by
  unfold wins
  rw [total_add]
  omega

private theorem upper (A N : Nat) : total window A N ≤ 5*wins A (N+4) := by
  have h (j : Nat) (hj : j≤4) : total bit (A+j) N ≤ wins A (N+4) := by
    apply Nat.le_trans (shift A N j)
    have e := weaken A (N+j) (4-j)
    rwa [show N+j+(4-j)=N+4 by omega] at e
  have p0 := h 0 (by decide)
  rw [Nat.add_zero] at p0
  have p1 := h 1 (by decide)
  have p2 := h 2 (by decide)
  have p3 := h 3 (by decide)
  have p4 := h 4 (by decide)
  rw [sum]
  omega

private theorem lower (A N : Nat) : N ≤ total window A N := by
  induction N generalizing A with
  | zero => exact Nat.zero_le _
  | succ N ih =>
    rw [total]
    have := one A
    have := ih (A+1)
    omega

theorem floor (A N : Nat) : N-4 ≤ 5*wins A N := by
  by_cases l : 4 ≤ N
  · have t := Nat.le_trans (lower A (N-4)) (upper A (N-4))
    rwa [Nat.sub_add_cancel l] at t
  · omega

private theorem all_one (h : total window A N = N) :
    ∀ x, A ≤ x → x < A+N → window x=1 := by
  induction N generalizing A with
  | zero => intro x l u; omega
  | succ N ih =>
    rw [total] at h
    have a := one A
    have b := lower (A+1) N
    intro x l u
    by_cases e : x=A
    · rw [e]; omega
    · exact ih (A := A+1) (by omega) x (by omega) (by omega)

/-- The final common win may coincide with the right endpoint of the
half-open counting interval. -/
def Contains (A N L : Nat) :=
  ∃ x, A ≤ x ∧ x+5*L ≤ A+N ∧ Band x L

private theorem cost (h : ¬ Contains A N L) (x : Nat) (l : A ≤ x)
    (u : x+5*L ≤ A+(N-4)) (len : 4 ≤ N) :
    5*L+1 ≤ total window x (5*L) := by
  have e := lower x (5*L)
  by_cases eq : total window x (5*L)=5*L
  · obtain ⟨y,a,b,p⟩ := locate (all_one eq)
    exact False.elim (h ⟨y,by omega,by omega,p⟩)
  · omega

private theorem no_band (len : 4 ≤ N) (h : ¬ Contains A N L) :
    N-4+(N-4)/(5*L) ≤ 5*wins A N := by
  have pay (j : Nat) (hj : 5*L*j ≤ N-4) :
      5*L*j+j ≤ total window A (5*L*j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ] at hj ⊢
      rw [total_add]
      have := cost h (A+5*L*j) (by omega) (by omega) len
      have := ih (by omega)
      omega
  have div := Nat.div_add_mod (N-4) (5*L)
  have mul := Nat.mul_div_le (N-4) (5*L)
  have first := pay _ mul
  have rest := lower (A+5*L*((N-4)/(5*L))) ((N-4)%(5*L))
  have whole := total_add window A (5*L*((N-4)/(5*L))) ((N-4)%(5*L))
  rw [div] at whole
  have cap := upper A (N-4)
  rw [Nat.sub_add_cancel len] at cap
  omega

theorem band_of_count (h : 5*wins A N < N-4+(N-4)/(5*L)) : Contains A N L := by
  have len : 4 ≤ N := by
    by_cases l : 4 ≤ N
    · exact l
    · rw [show N-4=0 by omega,Nat.zero_div] at h; omega
  exact Classical.byContradiction fun no => (Nat.not_lt_of_ge (no_band len no)) h

/-- A low count certifies simultaneous errors wholly inside this very
interval. It also determines how long the common run can be guaranteed. -/
theorem mistakes (h : 5*wins A N < N-4+(N-4)/(5*R+45)) :
    ∃ a, A ≤ a ∧ a+2+5*R < A+N ∧ Shared a R := by
  rw [show 5*R+45=5*(R+9) by omega] at h
  obtain ⟨x,l,u,p⟩ := band_of_count h
  exact ⟨x+3,by omega,by omega,p.mistakes⟩

theorem necessary (b : PaperBound 1 4 c ∨ PaperBound 2 3 c) (A N : Nat) :
    N-4+(N-4)/(5*((c+2)/5)+45) ≤ 5*wins A N := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨_,_,_,m⟩ := mistakes low
  have := m.lower b
  omega

end IMark.Long.CommonThin
