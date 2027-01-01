import IMark.Research.IntervalGates

/-!
# The complete true score sequence for d congruent to one modulo t

This proves the relevant case of Friman and Nivasch, Theorem 1.
Both boundary values and the phases between them follow from the
rules, with no assumptions about convergence.
-/

namespace IMark.Driven.IntervalSteps.Clock

variable {R : Rules} {t d i n : Nat}

theorem alpha_input (c : Clock R t d) (p : Before R t d i)
    (left : Left R t (start t d i) (alpha d i)) :
    ∀ k, k ∈ R.inputs (alpha d i) ↔ k=1 := by
  intro k
  have ht := c.size
  have hd := c.large
  cases i with
  | zero =>
    have h := left 1 (by rw [start];omega) (by rw [alpha];omega)
    rw [start,Nat.sub_zero,Nat.mod_eq_of_lt c.gt] at h
    rw [alpha,← Nat.mul_one d,c.single (by decide),h,eq_comm]
  | succ i =>
    have := c.widthB i
    have h := (p i rfl).right (alpha d i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left,Nat.mod_eq_of_lt c.gt] at h
    have e : swap t 1 = 1 := by unfold swap;repeat' first | omega | split
    rw [alpha,c.single (by omega),h,e,eq_comm]

theorem beta_input (c : Clock R t d)
    (left : Left R t (start t d i) (alpha d i)) :
    ∀ k, k ∈ R.inputs (beta t d i) ↔ k=0 := by
  intro k
  have ht := c.size
  have hd := c.large
  cases i with
  | zero =>
    have h := left t (by rw [start];omega) (by rw [alpha];omega)
    rw [start,Nat.sub_zero,Nat.mod_self] at h
    rw [beta,c.single (by omega),h,eq_comm]
  | succ i =>
    rw [beta,c.single (by omega)]
    -- The division follower is the first position after beta i.
    -- Its true score is the first digit of the new left block.
    have a := c.widthA (i+1)
    have z := left (start t d (i+1)) (by omega) (by omega)
    rw [Nat.sub_self,Nat.zero_mod,start] at z
    rw [z,eq_comm]

private theorem alpha_hit (c : Clock R t d) (p : Before R t d i)
    (left : Left R t (start t d i) (alpha d i)) : R.value (alpha d i) = t := by
  have ht := c.size
  have l := c.widthA i
  have m := c.alpha_input p left
  apply c.cert (by rw [m];omega)
  · intro n lt h
    rw [left n (by omega) lt]
    exact Nat.ne_of_lt (Nat.mod_lt _ (by omega))
  intro j hj
  by_cases one : j=1
  · exact .inr ((m _).mpr one)
  by_cases zero : j=0
  · exact .inl ⟨alpha d i-1,by omega,by omega,by
      simpa [zero] using c.left_tail left (by decide : 0 < 1) c.gt⟩
  exact .inl ⟨alpha d i-(t+1-j),by omega,by omega,by
    rw [c.left_tail left (by omega) (by omega),ite_eq_right (by omega)];omega⟩

private theorem beta_hit (c : Clock R t d)
    (left : Left R t (start t d i) (alpha d i))
    (right : Right R t (alpha d i) (beta t d i)) : R.value (beta t d i) = t := by
  have ht := c.size
  have l := c.widthB i
  have m := c.beta_input left
  apply c.cert (by rw [m];omega)
  · intro n lt h
    rw [right n (by omega) lt]
    exact Nat.ne_of_lt (swap_lt (Nat.mod_lt _ (by omega)))
  intro j hj
  by_cases zero : j=0
  · exact .inr ((m _).mpr zero)
  by_cases high : j+1=t
  · exact .inl ⟨beta t d i-(t-1),by omega,by omega,by
      rw [c.right_tail right (by omega) (by omega),ite_eq_left (by omega)];omega⟩
  exact .inl ⟨beta t d i-(t-1-j),by omega,by omega,by
    rw [c.right_tail right (by omega) (by omega),ite_eq_right (by omega)];omega⟩

/-- Alternating ordinary blocks and both exceptional scores at every scale. -/
theorem pattern (c : Clock R t d) (i : Nat) : Pattern R t d i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have past : Before R t d i := fun j eq => ih j (by omega)
    have a : Left R t (start t d i) (alpha d i) :=
      c.left_formula (fun _ _ => c.previous_left past) (fun _ => c.left_safe past)
    have b := c.alpha_hit past a
    have h := c.right_formula a b (fun _ => c.right_safe past a)
    exact ⟨a,b,h,c.beta_hit a h⟩

theorem value_lt (c : Clock R t d) (n : Nat) : R.value n ≤ t := by
  suffices h : ∀ i, n < start t d i → R.value n ≤ t from h (n+1) (by have := c.late (n+1);omega)
  intro i
  induction i with
  | zero => rw [start];omega
  | succ i ih =>
    intro hi
    by_cases e : n < start t d i
    · exact ih e
    rw [start] at hi
    have w := c.pattern i
    have ht := c.size
    rcases Nat.lt_trichotomy n (alpha d i) with l|l|l
    · rw [w.left n (by omega) l]
      exact Nat.le_of_lt (Nat.mod_lt _ (by omega))
    · rw [l,w.top];omega
    by_cases z : n=beta t d i
    · rw [z,w.bot];omega
    rw [w.right n l (by omega)]
    exact Nat.le_of_lt (swap_lt (Nat.mod_lt _ (by omega)))

end IMark.Driven.IntervalSteps.Clock
