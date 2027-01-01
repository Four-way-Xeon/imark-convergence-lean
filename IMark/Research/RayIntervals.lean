import IMark.Research.RayTrigger
import IMark.Research.RayCharges

/-!
# Lower bounds on arbitrary intervals from two kinds of evidence

For a positive target slope p, either one high centre supplies
10p units of loss every ten ternary exponents, or an aligned shell
estimate supplies p units every exponent. Both yield the same
statement for arbitrary intervals without any alignment conditions.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density PhaseDensity Cascade

variable {u v B M w p D s n j k b N : Nat}

/-- On the interval [D*n-s, D*(3*n)-s), the loss before any endpoint
correction is at least p. -/
def ShellLower (u v p B D s : Nat) : Prop :=
  ∀ n, B ≤ n → p + 5*count u v (D*n-s) (2*(D*n)) ≤ 4*(D*n)

/-- The extra exponent and the allowance for the two ends let the same
inequality cover both moving windows and entire prefixes. -/
def IntervalLower (u v p B : Nat) : Prop :=
  ∀ M w j : Nat, 1 ≤ M → B ≤ M → 3^(j+10)*M ≤ M+w →
    p*(j+1) + 5*count u v M w ≤ 2*w+14

private theorem aligned (h : ShellLower u v p B D s)
    (hn : B ≤ n) (ls : s ≤ D*n) (j : Nat) :
    p*j + 5*count u v (D*n-s) (D*(3^j*n)-D*n) ≤ 2*(D*(3^j*n)-D*n) := by
  induction j with
  | zero => simp [count,total]
  | succ j ih =>
    have large := Nat.le_mul_of_pos_left n (Nat.pow_pos (n := j) (by decide : 0 < 3))
    have big := Nat.mul_le_mul_left D large
    have next := h (3^j*n) (by omega)
    have eq : D*(3^(j+1)*n)-D*n = D*(3^j*n)-D*n + 2*(D*(3^j*n)) := by
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm D 3]
      omega
    rw [eq,Nat.mul_succ p]
    unfold count at ih next ⊢
    rw [total_add,show D*n-s+(D*(3^j*n)-D*n) = D*(3^j*n)-s by omega]
    omega

private theorem surround {a t : Nat} (g : Star u v) (lo : M ≤ a) (hi : a+t ≤ M+w)
    (mid : p+5*count u v a t ≤ 2*t) : p+5*count u v M w ≤ 2*w+14 := by
  have left := count_le g M (a-M)
  have right := count_le g (a+t) (M+w-(a+t))
  unfold count at mid left right ⊢
  rw [show w=a-M+(t+(M+w-(a+t))) by omega,total_add,Nat.add_sub_of_le lo,total_add]
  omega

theorem ShellLower.intervals (h : ShellLower u v p B D s) (g : Star u v)
    (hd : 1 ≤ D) (cap : D ≤ 120) (hs : s ≤ D) : IntervalLower u v p B := by
  intro M w j pos hm room
  have first : M+s ≤ D*(M+1) := by
    have := Nat.le_mul_of_pos_left M hd
    rw [Nat.mul_succ]
    omega
  have size : D*(M+1) ≤ 3^9*M := by
    have := Nat.mul_le_mul_right (M+1) cap
    rw [show 3^9=19683 by decide]
    omega
  have last := Nat.mul_le_mul_left (3^(j+1)) size
  rw [Nat.mul_left_comm (3^(j+1)) D,← Nat.mul_assoc (3^(j+1)) (3^9),
    ← Nat.pow_add,show j+1+9=j+10 by omega] at last
  have ordered := Nat.mul_le_mul_left D (Nat.le_mul_of_pos_left (M+1)
    (Nat.pow_pos (n := j+1) (by decide : 0 < 3)))
  exact surround g (by omega) (by omega) (aligned h (n := M+1) (by omega) (by omega) (j+1))

theorem triggered (g : Star u v) (hp : 1 ≤ p) (h : Trigger u v (10*p)) :
    IntervalLower u v p (3^(windowCost u*(10*p))) := by
  intro M w j _ hm room
  let a := j/10+1
  have up : 3^(10*a)*M ≤ M+w :=
    Nat.le_trans (Nat.mul_le_mul_right M
      (Nat.pow_le_pow_right (by decide) (by unfold a; omega))) room
  have lower := many_of_trigger g h (by omega) hm up
  have pay := Nat.mul_le_mul_left p (show j+1 ≤ 10*a by unfold a; omega)
  rw [← Nat.mul_assoc,Nat.mul_comm p 10] at pay
  have := deficit_upper g M w
  omega

theorem intervals14 (samples : Samples 1 4 k) (h : Phase14.Tail.Law b) (large : 2*b ≤ B) :
    IntervalLower 1 4 (10*k) B := by
  have estimate : ShellLower 1 4 (10*k) B 5 1 := by
    intro n hn
    have := h.exact (n := n) (by omega)
    have := seeds14 samples h
    rw [show 2*(5*n) = 10*n by omega]
    omega
  exact estimate.intervals (.inl ⟨rfl,rfl⟩) (by decide) (by decide) (by decide)

theorem intervals23 (samples : Samples 2 3 k) (h : Rays.Law b) (large : 4*b ≤ B) :
    IntervalLower 2 3 (15*k) B := by
  have estimate : ShellLower 2 3 (15*k) B 120 6 := by
    intro n hn
    have := RayCounts.exact_count h (n := n) (by omega)
    have := loss23 samples h
    rw [show 2*(120*n) = 240*n by omega]
    omega
  exact estimate.intervals (.inr ⟨rfl,rfl⟩) (by decide) (by decide) (by decide)

theorem IntervalLower.local (h : IntervalLower u v p B) (hp : 14 ≤ p)
    (pos : 1 ≤ M) (hm : B ≤ M) (room : 3^(j+10)*M ≤ M+w) :
    p*j + 5*count u v M w ≤ 2*w := by
  have e := h M w j pos hm room
  rw [Nat.mul_succ p] at e
  omega

theorem IntervalLower.prefix (h : IntervalLower u v p (3^b)) (g : Star u v)
    (hp : 21 ≤ p) (hn : 3^(b+10+j) ≤ N) : p*j + 5*count u v 0 N ≤ 2*N := by
  have pos : 0 < 3^b := Nat.pow_pos (by decide)
  have start : 3^b ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) hn
  have room : 3^(j+10)*3^b ≤ 3^b+(N-3^b) := by
    rw [← Nat.pow_add,Nat.add_sub_of_le start,show j+10+b=b+10+j by omega]
    exact hn
  have tail := h (3^b) (N-3^b) j pos (Nat.le_refl _) room
  rw [Nat.mul_succ p] at tail
  have head := count_le g 0 (3^b)
  unfold count at head tail ⊢
  have split_at := total_add (mark u v) 0 (3^b) (N-3^b)
  rw [Nat.add_sub_of_le start,Nat.zero_add] at split_at
  omega

/-- A fully quantified additive constant, even below the onset
of the moving-window estimate. -/
theorem IntervalLower.all_prefix (h : IntervalLower u v p (3^b)) (g : Star u v)
    (hp : 21 ≤ p) (hn : 3^j ≤ N) :
    p*j + 5*count u v 0 N ≤ 2*N+p*(b+10) := by
  by_cases big : b+10 ≤ j
  · have low := h.prefix g hp (j := j-(b+10))
      (by rwa [Nat.add_sub_of_le big])
    rw [Nat.mul_sub] at low
    omega
  have cut := Nat.mul_le_mul_left p (show j+1 ≤ b+10 by omega)
  rw [Nat.mul_succ] at cut
  have := count_le g 0 N
  omega

private theorem onset {a N d : Nat} (hd : d ≤ 3000) (eq : N = 3^(a*k)) (hk : 751 ≤ k)
    (bound : b ≤ 3^d*N) : 4*b ≤ 3^((a+4)*k) := by
  have high := Nat.mul_le_mul (show 4 ≤ 3^2 by decide) bound
  rw [eq,← Nat.pow_add,← Nat.pow_add] at high
  exact Nat.le_trans high (Nat.pow_le_pow_right (by decide) (by rw [Nat.add_mul]; omega))

/-- The two alternatives for a sample of the first game. The second
hypothesis only needs a tail law in the absence of one late centre. -/
theorem from_samples14 (s : Samples 1 4 k) (hk : 8 ≤ k)
    (rule : ∀ N : Nat, 1 ≤ N → (∀ x, N ≤ x → 5 ∣ x → value 1 4 x ≠ 0) →
      ∃ b, b ≤ 3^3000*N ∧ Phase14.Tail.Law b) :
    IntervalLower 1 4 (10*k) (3^(87900*k)) := by
  rw [show 87900*k = windowCost 1*(10*(10*k)) by
    change 87900*k = 879*(10*(10*k)); omega]
  by_cases h : Trigger 1 4 (10*(10*k))
  · exact triggered (.inl ⟨rfl,rfl⟩) (by omega) h
  have hk' : 751 ≤ 10*(10*k) := by omega
  obtain ⟨b,below,law⟩ := rule (3^(shellCost 1*(10*(10*k)))) (Nat.pow_pos (by decide))
    (fun x l d z => h ⟨x,l,d,z⟩)
  have high := onset (a := shellCost 1) (Nat.le_refl _) rfl hk' below
  exact intervals14 s law (Nat.le_trans (Nat.mul_le_mul_right b (by decide : 2 ≤ 4)) high)

theorem from_samples23 (s : Samples 2 3 k) (hk : 6 ≤ k)
    (rule : ∀ N : Nat, 1 ≤ N → (∀ x, N ≤ x → 5 ∣ x → value 2 3 x ≠ 0) →
      ∃ b, b ≤ 3^3000*N ∧ Rays.Law b) :
    IntervalLower 2 3 (15*k) (3^(258750*k)) := by
  rw [show 258750*k = windowCost 2*(10*(15*k)) by
    change 258750*k = 1725*(10*(15*k)); omega]
  by_cases h : Trigger 2 3 (10*(15*k))
  · exact triggered (.inr ⟨rfl,rfl⟩) (by omega) h
  have hk' : 751 ≤ 10*(15*k) := by omega
  obtain ⟨b,below,law⟩ := rule (3^(shellCost 2*(10*(15*k)))) (Nat.pow_pos (by decide))
    (fun x l d z => h ⟨x,l,d,z⟩)
  exact intervals23 s law (onset (Nat.le_refl _) rfl hk' below)

end IMark.Long.OutcomeLoss.Direction
