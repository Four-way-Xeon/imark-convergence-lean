import IMark.Research.WrongPattern

/-!
# Uniform block frequencies in a permanently incorrect outcome guess

The error in a block of length N ≤ 3^k is bounded by a constant times
k+1. The constant is independent of the block location. The estimates
apply to guesses with arbitrary initial values as soon as they follow
the prescribed game recurrence.
-/

namespace IMark.Long.Wrong

open Rank Stars Density PhaseDensity

variable {u v n a b A B C N k d t p : Nat} {f w z : Nat → Nat}

/-- Integer form of a uniform logarithmic error in the frequency p/10. -/
def LogError (w : Nat → Nat) (p : Nat) : Prop :=
  ∃ C : Nat, ∀ k A N : Nat, N ≤ 3^k →
    10*total w A N ≤ p*N+C*(k+1) ∧ p*N ≤ 10*total w A N+C*(k+1)

private theorem within (w : Nat → Nat) (hl : a ≤ b) (hr : b+n ≤ a+N) :
    total w b n ≤ total w a N := by
  rw [show N = (b-a)+(n+(a+N-b-n)) by omega,total_add,Nat.add_sub_of_le hl,total_add w b]
  omega

private theorem one (w : Nat → Nat) (hl : a ≤ n) (hr : n < a+N) :
    w n ≤ total w a N := by
  have hh := within w hl (show n+1 ≤ a+N by omega)
  simpa [total] using hh

private theorem cap (h : ∀ n, w n ≤ 1) (a N : Nat) : total w a N ≤ N := by
  induction N generalizing a with
  | zero => exact Nat.le_refl _
  | succ N ih => rw [total];have := h a;have := ih (a+1);omega

private theorem add (w z : Nat → Nat) (a N : Nat) :
    total (fun n => w n+z n) a N = total w a N + total z a N := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih => rw [total,ih,total,total];omega

private theorem shift (w : Nat → Nat) (a N t : Nat) :
    total (fun n => w (n+t)) a N = total w (a+t) N := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih => rw [total,ih,total,show a+1+t = a+t+1 by omega]

private theorem price_of_rare (h : Rare w B C) (hu : ∀ n, w n ≤ 1)
    (hl : N ≤ 3^k) (A : Nat) :
    total w A N ≤ (2*B+C+1)*(k+1) := by
  apply Nat.le_trans (within w (Nat.le_refl A) (Nat.add_le_add_left hl A))
  clear hl
  induction k with
  | zero => have := cap hu A 1; simp at *;omega
  | succ k ih =>
    rw [Nat.pow_succ,show 3^k*3 = 3^k+2*3^k by omega,total_add,
      Nat.mul_succ (2*B+C+1) (k+1)]
    apply Nat.add_le_add ih
    by_cases hb : B ≤ A+3^k
    · have hi := within w (Nat.le_refl (A+3^k))
        (show A+3^k+2*3^k ≤ A+3^k+2*(A+3^k) by omega)
      have := h _ hb
      omega
    have := cap hu (A+3^k) (2*3^k)
    omega

private theorem divide_sum (w : Nat → Nat) (hd : d = 2 ∨ d = 3)
    (h : ∀ a, total w a N ≤ C) (a : Nat) :
    total (fun n => w (n/d)) a N ≤ d*C := by
  have group (x k : Nat) : total (fun n => w (n/d)) (d*x) (d*k) = d*total w x k := by
    induction k with
    | zero => simp [total]
    | succ k ih =>
      rw [Nat.mul_succ d k,total_add,ih,← Nat.mul_add,total_add w x k 1]
      have repeated (i : Nat) (hi : i < d) : (d*(x+k)+i)/d = x+k := by
        rcases hd with rfl|rfl <;> omega
      rcases hd with hd|hd
      · subst d
        simp only [total,Nat.add_zero,repeated 1 (by decide)]
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
        omega
      subst d
      simp only [total,Nat.add_zero,show 3*(x+k)+1+1 = 3*(x+k)+2 by omega,
        repeated 1 (by decide),repeated 2 (by decide)]
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
      omega
  by_cases hn : N = 0
  · simp [hn,total]
  have low : d*(a/d) ≤ a := Nat.mul_div_le _ _
  have high : a+N ≤ d*(a/d)+d*N := by rcases hd with rfl|rfl <;> omega
  apply Nat.le_trans (within _ low high)
  rw [group]
  exact Nat.mul_le_mul_left _ (h _)

private theorem windows (h : ∀ a, total w a N ≤ C) (a t : Nat) :
    total (fun n => total w n t) a N ≤ t*C := by
  induction t generalizing a with
  | zero =>
    have zero (a k : Nat) : total (fun _ => 0) a k = 0 := by
      induction k generalizing a with
      | zero => rfl
      | succ k ih => rw [total,ih]
    simp only [total,zero,Nat.zero_mul,Nat.le_refl]
  | succ t ih =>
    simp only [total,add]
    have shifted := shift (fun n => total w n t) a N 1
    rw [shifted,Nat.succ_mul,Nat.add_comm _ C]
    exact Nat.add_le_add (h a) (ih (a+1))

private noncomputable def price (u v n : Nat) :=
  mismatch u v n + total (fun x => mismatch u v (x/2)+mismatch u v (x/3)) (n-5) 6

private theorem agrees (h : mismatch u v n = 0) : value u v n = 0 ↔ Matching.Ideal u v n := by
  unfold mismatch at h
  split at h
  · assumption
  omega

private theorem clean (h : price u v n = 0) : Clean u v n := by
  unfold price at h
  refine ⟨agrees (by omega),?_⟩
  intro x hl hr d hd
  have hs := one (fun y => mismatch u v (y/2)+mismatch u v (y/3))
    (show n-5 ≤ x by omega) (show x < n-5+6 by omega)
  apply agrees
  rcases hd with rfl|rfl <;> omega

private theorem prices (h : ∀ a, total (mismatch u v) a N ≤ C) (ha : 5 ≤ a) :
    total (price u v) a N ≤ 31*C := by
  let g := fun x => mismatch u v (x/2)+mismatch u v (x/3)
  have hg (b : Nat) : total g b N ≤ 5*C := by
    rw [show g = fun x => mismatch u v (x/2)+mismatch u v (x/3) from rfl,add]
    have := divide_sum _ (by decide : 2 = 2 ∨ 2 = 3) h b
    have := divide_sum _ (by decide : 3 = 2 ∨ 3 = 3) h b
    omega
  have swap (b n : Nat) (hb : 5 ≤ b) :
      total (fun x => total g (x-5) 6) b n = total (fun x => total g x 6) (b-5) n := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      conv => rhs;rw [total]
      rw [total,ih _ (by omega),show b+1-5=b-5+1 by omega]
  change total (fun n => mismatch u v n+total g (n-5) 6) a N ≤ _
  rw [add,swap _ _ ha]
  have := windows hg (a-5) 6
  have := h a
  omega

private theorem obs_le (u v : Nat) (f : Nat → Nat) (err : Bool) (n : Nat) :
    observed u v f err n ≤ 1 := by unfold observed;split <;> split <;> decide

private theorem tmp_le (u v : Nat) (err : Bool) (n : Nat) :
    template u v err n ≤ 1 := by unfold template;split;decide;split <;> decide

private theorem paid (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f)
    (err : Bool) (ha : a+limit u a+12 ≤ A) (N : Nat) :
    total (observed u v f err) A N ≤ total (template u v err) A N + total (price u v) A N ∧
    total (template u v err) A N ≤ total (observed u v f err) A N + total (price u v) A N := by
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    simp only [total]
    have := ih (A := A+1) (by omega)
    by_cases h : price u v A = 0
    · rw [match_counts g hf he (clean h) ha]
      omega
    have := obs_le u v f err A
    have := tmp_le u v err A
    omega

private theorem periodic (g : Star u v) (err : Bool) (A N : Nat) :
    10*total (template u v err) A N ≤ perTen err*N+300 ∧
      perTen err*N ≤ 10*total (template u v err) A N+300 := by
  have exact_period (q : Nat) :
      total (template u v err) A (30*q) = 3*perTen err*q := by
    induction q with
    | zero => simp [total]
    | succ q ih => rw [Nat.mul_succ 30,total_add,ih,thirty g,Nat.mul_succ]
  have rem := total_add (template u v err) A (30*(N/30)) (N%30)
  rw [Nat.div_add_mod,exact_period] at rem
  have := cap (tmp_le u v err) (A+30*(N/30)) (N%30)
  cases err <;> simp only [perTen,Bool.false_eq_true,ite_false,ite_true] at * <;> omega

private theorem move (h : ∀ n, w n ≤ 1) (A N t : Nat) :
    total w A N ≤ total w (A+t) N+t ∧ total w (A+t) N ≤ total w A N+t := by
  have hx := total_add w A N t
  rw [Nat.add_comm N t,total_add] at hx
  have := cap h A t
  have := cap h (A+N) t
  omega

/-- The same constant works in every interval, with no restriction on
how far to the right the interval begins. -/
theorem logarithmic (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f)
    (err : Bool) : LogError (observed u v f err) (perTen err) := by
  obtain ⟨B,C,hr⟩ := sparse g hf he
  let T := a+limit u a+12
  let D := 2*B+C+1
  refine ⟨310*D+(300+10*T),?_⟩
  intro k A N hl
  have hm (n : Nat) : mismatch u v n ≤ 1 := by unfold mismatch;split <;> decide
  have hp : total (price u v) (A+T) N ≤ 31*(D*(k+1)) :=
    prices (price_of_rare hr hm hl) (by unfold T;omega)
  obtain ⟨hu,hd⟩ := paid g hf he err (A := A+T) (by unfold T;omega) N
  have := periodic g err (A+T) N
  have := move (obs_le u v f err) A N T
  rw [Nat.add_mul,Nat.mul_assoc 310]
  have := Nat.le_mul_of_pos_right (300+10*T) (by omega : 0 < k+1)
  omega

theorem errors (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f) :
    LogError (observed u v f true) 7 := logarithmic g hf he true

theorem guesses (g : Star u v) (hf : Follows u v a f) (he : ¬ Settles u v f) :
    LogError (observed u v f false) 3 := logarithmic g hf he false

/-- Uniform frequency p/10. The relative tolerance in the count is
1/(10q), with arbitrary q > 0. -/
def Frequency (w : Nat → Nat) (p : Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ L, ∀ A N : Nat, L ≤ N →
    q*(10*total w A N) ≤ q*(p*N)+N ∧ q*(p*N) ≤ q*(10*total w A N)+N

private theorem bracket (hn : 0 < N) : ∃ j : Nat, 3^j ≤ N ∧ N ≤ 3^(j+1) := by
  suffices h : ∀ k : Nat, N ≤ 3^k → ∃ j : Nat, 3^j ≤ N ∧ N ≤ 3^(j+1) from
    h N (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  intro k
  induction k with
  | zero => intro h;exact ⟨0,by simp;omega,by simp at h ⊢;omega⟩
  | succ k ih =>
    intro h
    by_cases hk : N ≤ 3^k
    · exact ih hk
    exact ⟨k,by omega,h⟩

private theorem small (r : Nat) (hn : 4*r*r+1 ≤ N) (hk : 3^k ≤ N) :
    r*(k+2) ≤ N := by
  have quad (j : Nat) : (j+2)*(j+2) ≤ 4*3^j := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [Nat.pow_succ,show j+1+2=j+2+1 by omega,Nat.mul_succ,Nat.succ_mul]
      have := Nat.le_mul_of_pos_left (j+2) (by omega : 0 < j+2)
      have := Nat.mul_le_mul_right (j+2) (show 2 ≤ j+2 by omega)
      omega
  by_cases hl : k+2 ≤ 4*r
  · have := Nat.mul_le_mul_right r hl
    rw [Nat.mul_comm r]
    omega
  have hu := Nat.mul_le_mul_right (k+2) (show 4*r ≤ k+2 by omega)
  rw [Nat.mul_assoc] at hu
  have := quad k
  omega

theorem LogError.frequency (h : LogError w p) : Frequency w p := by
  obtain ⟨C,hc⟩ := h
  intro q _
  refine ⟨4*(q*C)*(q*C)+1,?_⟩
  intro A N hn
  obtain ⟨j,hl,hr⟩ := bracket (by omega : 0 < N)
  obtain ⟨hu,hd⟩ := hc (j+1) A N hr
  have hp := small (q*C) hn hl
  have h₁ := Nat.mul_le_mul_left q hu
  have h₂ := Nat.mul_le_mul_left q hd
  rw [Nat.mul_add,← Nat.mul_assoc q C,show j+1+1 = j+2 by omega] at h₁ h₂
  omega

theorem settled_errors (he : Settles u v f) : LogError (observed u v f true) 0 := by
  obtain ⟨t,ht⟩ := he
  have zero (a N : Nat) (ha : t ≤ a) : total (observed u v f true) a N = 0 := by
    induction N generalizing a with
    | zero => rfl
    | succ N ih =>
      rw [total,ih _ (by omega),observed,ite_eq_left (by decide),ite_eq_left (ht a ha)]
  refine ⟨10*t,?_⟩
  intro k A N _
  have := (move (obs_le u v f true) A N t).1
  rw [zero (A+t) _ (by omega)] at this
  have := Nat.le_mul_of_pos_right (10*t) (by omega : 0 < k+1)
  omega

/-- A fixed-start guess has error frequency either zero or seven tenths.
No other positive frequency and no nonconvergent frequency is possible. -/
theorem alternatives (g : Star u v) (hf : Follows u v a f) :
    (Settles u v f ∧ Frequency (observed u v f true) 0) ∨
    (¬ Settles u v f ∧ Frequency (observed u v f true) 7 ∧
      Frequency (observed u v f false) 3) := by
  by_cases he : Settles u v f
  · exact .inl ⟨he,(settled_errors he).frequency⟩
  exact .inr ⟨he,(errors g hf he).frequency,(guesses g hf he).frequency⟩

/-- A single sequence of arbitrarily long blocks with at least half the
outcomes correct forces complete eventual agreement in the zero layer. -/
theorem settles_iff_half (g : Star u v) (hf : Follows u v a f) :
    Settles u v f ↔
      ∀ L, ∃ A N, L ≤ N ∧ 2*total (observed u v f true) A N ≤ N := by
  constructor
  · intro h L
    obtain ⟨K,hk⟩ := (settled_errors h).frequency 1 (by decide)
    have := hk 0 (K+L) (by omega)
    exact ⟨0,K+L,by omega,by omega⟩
  intro h
  apply Classical.byContradiction
  intro he
  obtain ⟨K,hk⟩ := (errors g hf he).frequency 1 (by decide)
  obtain ⟨A,N,hn,hc⟩ := h (K+1)
  have := hk A N (by omega)
  omega

/-- Only the all-zero guess is needed for the test at each starting heap. -/
theorem pointwise_iff_half (g : Star u v) :
    Pointwise u v ↔ ∀ a L, ∃ A N, L ≤ N ∧
      2*total (observed u v (guess u v a 0) true) A N ≤ N := by
  rw [pointwise_iff_correct g]
  exact forall_congr' fun a => settles_iff_half g (guess_zero_legal g a).1

end IMark.Long.Wrong
