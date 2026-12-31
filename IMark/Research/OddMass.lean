import IMark.Research.OddMassStep

/-!
# Ternary contraction when left exceptions are absent

Centres are sampled at spacing ten, starting at an odd heap. A strip
only excludes the immediately preceding zeros at spacing five.
With three successive strips, the weighted total grows by a factor
at most 299/100 after adding 208 to both totals. The same operation
triples the length of the sample.
-/

namespace IMark.Long.OddMass

variable {a q n k j t : Nat}

/-- Sum over q, q+10, ..., q+10*(n-1). -/
def total (q : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => weight q + total (q+10) n

theorem total_le (q n : Nat) : total q n ≤ 135*n := by
  induction n generalizing q with
  | zero => simp [total]
  | succ n ih =>
    rw [total]
    have := ih (q+10)
    have := weight_le q
    omega

theorem total_add (q m n : Nat) :
    total q (m+n) = total q m + total (q+10*m) n := by
  induction m generalizing q with
  | zero => simp [total]
  | succ m ih =>
    rw [Nat.succ_add,total,total,ih,show q+10+10*m = q+10*(m+1) by omega]
    omega

/-- Add the local inequalities with no loss at the inner boundaries. -/
theorem sum_step (hq : 144 ≤ q) (ho : q%2 = 1)
    (h : ∀ j, j < n → Calm (q+10*j)) :
    100*total (3*q) (3*n) + edge q ≤ 299*total q n + edge (q+10*n) := by
  induction n generalizing q with
  | zero => simp [total]
  | succ n ih =>
    have hp := step hq ho (by simpa using h 0 (by omega))
    have h' := ih (q := q+10) (by omega) (by omega)
      (fun j hj => by rw [show q+10+10*j = q+10*(j+1) by omega]; exact h _ (by omega))
    rw [show 3*(q+10) = 3*q+30 by omega,
      show q+10+10*n = q+10*(n+1) by omega] at h'
    rw [show 3*(n+1) = 3*n+1+1+1 by omega,total,total,total,total,
      show 3*q+10+10 = 3*q+20 by omega,show 3*q+20+10 = 3*q+30 by omega]
    omega

/-- A left exception would be a true zero just before a centre. -/
def Strip (a n : Nat) : Prop :=
  ∀ m, a ≤ m+128 → m ≤ a+10*n+180 → (m+1)%5 = a%5 → value 2 3 m ≠ 0

/-- Consecutive ternary dilations, including both endpoints. -/
def Tower (a n k : Nat) : Prop :=
  ∀ j, j ≤ k → Strip (3^j*a) (3^j*n)

theorem Tower.level (h : Tower a n (k+1)) :
    Strip (3*(3^k*a)) (3*(3^k*n)) := by
  simpa only [Nat.pow_succ',Nat.mul_assoc] using h (k+1) (by omega)

theorem Tower.lower (h : Tower a n k) (h' : j ≤ k) : Tower a n j :=
  fun i hi => h i (Nat.le_trans hi h')

theorem calm (h₀ : Strip a n) (h₁ : Strip (3*a) (3*n)) (h₂ : Strip (3*(3*a)) (3*(3*n)))
    (hj : j < 3*n) : Calm (3*a+10*j) := by
  intro d hd m lo hi hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl
  · exact h₂ m (by omega) (by omega) (by omega)
  · exact h₁ m (by omega) (by omega) (by omega)
  exact h₀ m (by omega) (by omega) (by omega)

/-- 199*208 is one larger than the maximum potential. -/
theorem contract (ha : 48 ≤ a) (odd : a%2 = 1)
    (h₀ : Strip a n) (h₁ : Strip (3*a) (3*n)) (h₂ : Strip (3*(3*a)) (3*(3*n))) :
    100*(total (3*(3*a)) (3*(3*n))+208) ≤ 299*(total (3*a) (3*n)+208) := by
  have h := sum_step (q := 3*a) (n := 3*n) (by omega) (by omega)
    (fun _ hj => calm h₀ h₁ h₂ hj)
  have e := edge_le (3*a+10*(3*n))
  omega

theorem dilate (ha : 48 ≤ a) (odd : a%2 = 1) (k : Nat) :
    48 ≤ 3^k*a ∧ (3^k*a)%2 = 1 := by
  induction k with
  | zero => simpa using And.intro ha odd
  | succ k ih =>
    rw [Nat.pow_succ',Nat.mul_assoc]
    omega

theorem scaled (k m : Nat) : 3^(k+1)*m = 3*(3^k*m) := by
  rw [Nat.pow_succ', Nat.mul_assoc]

/-- The count on 3^(k+1)*n sampled odd centres is bounded by this
weighted total, even though the scale factor in the numerator is
strictly below three. -/
theorem Tower.estimate (h : Tower a n (k+1)) (ha : 48 ≤ a) (odd : a%2 = 1) :
    100^k*(total (3^(k+1)*a) (3^(k+1)*n)+208) ≤ 299^k*(405*n+208) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero,Nat.zero_add,Nat.pow_one,Nat.one_mul]
    have := total_le (3*a) (3*n)
    omega
  | succ k ih =>
    have prev := h.lower (by omega : k+1 ≤ k+1+1)
    have old := ih prev
    obtain ⟨big,o⟩ := dilate ha odd k
    have latest := h.level
    rw [scaled k a,scaled k n] at latest
    have next := contract big o (h _ (by omega)) prev.level latest
    rw [← scaled k a,← scaled k n,← scaled (k+1) a,← scaled (k+1) n] at next
    rw [Nat.pow_succ 100,Nat.pow_succ 299,Nat.mul_assoc (100^k),Nat.mul_assoc (299^k)]
    apply Nat.le_trans (Nat.mul_le_mul_left _ next)
    rw [Nat.mul_left_comm (100^k),Nat.mul_left_comm (299^k)]
    exact Nat.mul_le_mul_left 299 old

end IMark.Long.OddMass
