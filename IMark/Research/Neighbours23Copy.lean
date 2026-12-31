import IMark.Research.Neighbours23

/-!
# Repetition from the two one-sided quotient tests

Every patch copies a word at a displacement by a factor of six.
Right patches copy the actual opening, from heap one onwards. The
centre immediately before the copy can have either outcome.
All lengths are expressed by strict upper bounds on positive offsets.
-/

namespace IMark.Long.Neighbours23

open Tracks

variable {r : Bool} {x y k t L M : Nat}

/-- The centre itself is deliberately excluded. -/
def Same (x y L : Nat) : Prop :=
  ∀ t, 0 < t → t < L → (Z (x+t) ↔ Z (y+t))

theorem Same.trim (h : Same x y L) (hm : M ≤ L) : Same x y M :=
  fun t ht e => h t ht (by omega)

theorem zero_rule (h : 3 ≤ x) :
    Z x ↔ ¬ Z (x-3) ∧ ¬ Z (x-2) ∧
      (2 ∣ x → ¬ Z (x/2)) ∧ (3 ∣ x → ¬ Z (x/3)) := by
  constructor
  · intro z
    obtain ⟨a,b,_⟩ := (real_zero_iff (by decide) (by decide) h).mp z
    refine ⟨a,b,fun hd => ?_,fun hd => ?_⟩
    · exact quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2) = x by omega])
    · exact quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3) = x by omega])
  · rintro ⟨a,b,c,d⟩
    apply (real_zero_iff (by decide : 0 < 2) (by decide : 2 < 3) h).mpr
    refine ⟨a,b,?_⟩
    intro g
    exact (gate_cases g).elim (fun e => c e.1 e.2) (fun e => d e.1 e.2)

/-- Equal seeds and matching parent words imply twice as long a match. -/
theorem Same.double (hx : 6 ∣ x) (hy : 6 ∣ y) (base : Same x y 4)
    (two : Same (x/2) (y/2) L) (three : Same (x/3) (y/3) L) :
    Same x y (2*L) := by
  intro t ht hi
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 4
    · exact base t ht small
    rw [zero_rule (by omega : 3 ≤ x+t),zero_rule (by omega : 3 ≤ y+t),
      show x+t-3 = x+(t-3) by omega,show x+t-2 = x+(t-2) by omega,
      show y+t-3 = y+(t-3) by omega,show y+t-2 = y+(t-2) by omega,
      ih (t-3) (by omega) (by omega) (by omega),ih (t-2) (by omega) (by omega) (by omega),
      show (x+t)/2 = x/2+t/2 by omega,show (x+t)/3 = x/3+t/3 by omega,
      show (y+t)/2 = y/2+t/2 by omega,show (y+t)/3 = y/3+t/3 by omega,
      two (t/2) (by omega) (by omega),three (t/3) (by omega) (by omega),
      show (2 ∣ x+t) = (2 ∣ y+t) by apply propext; omega,
      show (3 ∣ x+t) = (3 ∣ y+t) by apply propext; omega]

private theorem Patch.after_left (h : Patch false x (k+1)) : ¬ Z (x+1) := by
  have := h.aligned
  rw [show x+1 = x-1+2 by omega]
  exact add_u_ne (by decide) h.left

theorem Patch.initial (h : Patch r x (k+2)) :
    (Z (x+1) ↔ r = true) ∧ ¬ Z (x+2) ∧
      (Z (x+3) ↔ r = false ∧ ¬ Z x) := by
  have := h.aligned
  cases r
  · refine ⟨iff_of_false h.after_left (by decide),?_,?_⟩
    · rw [show x+2 = x-1+3 by omega]
      exact add_v_ne (by decide) h.left
    rw [zero_rule (by omega),show x+3-3 = x by omega,show x+3-2 = x+1 by omega,
      show (x+3)/3 = x/3+1 by omega]
    simp [h.after_left,h.third.after_left,show ¬ 2 ∣ x+3 by omega]
  · refine ⟨iff_of_true h.right rfl,?_,iff_of_false (add_u_ne (by decide) h.right)
      (fun e => by cases e.1)⟩
    rw [show x+2 = 2*(x/2+1) by omega]
    exact fun z => quotient_ne (.inl rfl) (by omega) z h.half.right

private theorem base_of_three
    (a : Z (x+1) ↔ Z (y+1)) (b : ¬ Z (x+2)) (c : ¬ Z (y+2))
    (d : Z (x+3) ↔ Z (y+3)) : Same x y 4 := by
  intro t ht hi
  rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl|rfl|rfl
  · exact a
  · exact iff_of_false b c
  · exact d

/-- The words following x and x/6 agree at all these offsets.
This works on both sides, even if the opening is never copied. -/
theorem Patch.diagonal_copy (h : Patch r x (k+5)) :
    Same x (x/6) (4*2^k) := by
  induction k generalizing x with
  | zero =>
    obtain ⟨a,b,c⟩ := h.initial
    obtain ⟨d,e,f⟩ := h.sixth.initial
    apply base_of_three (a.trans d.symm) b e
    rw [c,f,h.diagonal]
  | succ k ih =>
    have old := ih (h.trim (m := k+5) (by omega))
    have le : 4 ≤ 4*2^k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    rw [Nat.pow_succ,show 4*(2^k*2) = 2*(4*2^k) by omega]
    apply Same.double h.aligned.1 h.sixth.aligned.1 (old.trim le)
    · rw [show x/6/2 = x/2/6 by omega]
      exact ih h.half
    · rw [show x/6/3 = x/3/6 by omega]
      exact ih h.third

private theorem one : Z 1 := by
  unfold Z
  rw [value_eq,mex_eq_zero_iff]
  simp [moves,IMark.moves,divisions]

private theorem Patch.right_base (h : Patch true x (k+1)) : Same x 0 4 := by
  have := h.aligned
  have two : ¬ Z 2 :=
    fun z => quotient_ne (.inl rfl) (by decide : 0 < 1) z one
  refine base_of_three (iff_of_true h.right one) ?_ two
    (iff_of_false (add_u_ne (by decide) h.right) (add_u_ne (by decide) one))
  rw [show x+2 = 2*(x/2+1) by omega]
  exact fun z => quotient_ne (.inl rfl) (by omega) z h.half.right

/-- The binary opening from heap one is reproduced exactly. -/
theorem Patch.opening (h : Patch true x (k+1)) : Same x 0 (4*2^k) := by
  induction k generalizing x with
  | zero => exact h.right_base
  | succ k ih =>
    rw [Nat.pow_succ,show 4*(2^k*2) = 2*(4*2^k) by omega]
    exact Same.double h.aligned.1 (by decide) h.right_base (ih h.half) (ih h.third)

/-- For any target centre status we can choose the top or one of
its two parents and keep all but one quotient layer. -/
theorem Patch.choose (h : Patch r x (k+3)) (b : Bool) :
    ∃ y, Patch r y (k+2) ∧ (Z y ↔ b = true) := by
  by_cases e : Z x
  · cases b
    · exact ⟨x/2,h.half,iff_of_false (h.nor.mp e).1 (by decide)⟩
    · exact ⟨x,h.trim (by omega),iff_of_true e rfl⟩
  · cases b
    · exact ⟨x,h.trim (by omega),iff_of_false e (by decide)⟩
    · by_cases z : Z (x/2)
      · exact ⟨x/2,h.half,iff_of_true z rfl⟩
      have w : Z (x/3) := Classical.byContradiction fun w => e (h.nor.mpr ⟨z,w⟩)
      exact ⟨x/3,h.third,iff_of_true w rfl⟩

theorem Deep.occurrence (h : Deep r) (b : Bool) (N k : Nat) :
    ∃ y, N < y ∧ Patch r y k ∧ (Z y ↔ b = true) := by
  obtain ⟨x,p⟩ := h (N+k+3)
  obtain ⟨y,q,e⟩ := p.choose b
  have e₁ := Nat.le_of_dvd q.pos q.dvd
  exact ⟨y,Nat.lt_of_le_of_lt (by omega : N ≤ N+k+2)
    (Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide)) e₁),q.trim (by omega),e⟩

theorem Deep.diagonal_copy (h : Deep r) (b : Bool) (N L : Nat) :
    ∃ y, N < y ∧ 6^L ∣ y ∧ (Z y ↔ b = true) ∧
      (Z (6*y) ↔ Z y) ∧ Same (6*y) y L := by
  obtain ⟨x,hx,p,e⟩ := h.occurrence b (6*N) (L+5)
  have lo : L < 2^L := Nat.lt_pow_self (by decide)
  have := p.aligned
  refine ⟨x/6,by omega,(p.sixth.trim (m := L) (by omega)).dvd,p.diagonal.symm.trans e,?_⟩
  rw [show 6*(x/6) = x by omega]
  exact ⟨p.diagonal,p.diagonal_copy.trim (by omega)⟩

theorem Deep.opening (h : Deep true) (b : Bool) (N L : Nat) :
    ∃ y, N < y ∧ 6^L ∣ y ∧ (Z y ↔ b = true) ∧ Same y 0 L := by
  obtain ⟨y,hy,p,e⟩ := h.occurrence b N (L+1)
  have lo : L < 2^L := Nat.lt_pow_self (by decide)
  exact ⟨y,hy,(p.trim (m := L) (by omega)).dvd,e,p.opening.trim (by omega)⟩

end IMark.Long.Neighbours23
