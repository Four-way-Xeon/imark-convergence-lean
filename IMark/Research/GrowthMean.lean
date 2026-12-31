import IMark.Research.GrowthSquare

/-!
# A sharp threshold for the average ten-heap count on exponent squares

A maximal ten-heap count is four. We allow defects and sum their
sizes over i,j < N at x·2^i·3^j. The supremal large-square average
can approach four exactly when the projection weights are unbounded.
The bound in the other direction counts disjoint deficient squares.
Neither direction presupposes convergence or an automaton.
-/

namespace IMark.Long.GrowthSquare

open Density
open Rank (Star)

variable {u v x i j k c b N K A B : Nat}

def defect (u v x i j : Nat) := 4-count u v (place x i j) 10

/-- Sum of the local shortfalls on a half-open rectangle. -/
def loss (u v x i j A B : Nat) :=
  total (fun a => total (defect u v x a) j B) i A

def shortfall (u v x N : Nat) := loss u v x 0 0 N N

private theorem sums (f g : Nat → Nat) (i A : Nat) :
    total (fun a => f a+g a) i A = total f i A+total g i A := by
  induction A generalizing i with
  | zero => rfl
  | succ A ih => rw [total,ih,total,total]; omega

private theorem split_rows (u v x i j A B k : Nat) :
    loss u v x i j (A+k) B = loss u v x i j A B+loss u v x (i+A) j k B :=
  total_add _ _ _ _

private theorem split_cols (u v x i j A B k : Nat) :
    loss u v x i j A (B+k) = loss u v x i j A B+loss u v x i (j+B) A k := by
  unfold loss
  simp only [total_add _ j B k]
  exact sums _ _ _ _

private theorem sub (ha : A ≤ N) (hb : B ≤ N) :
    loss u v x 0 0 A B ≤ shortfall u v x N := by
  have r := split_rows u v x 0 0 A N (N-A)
  have s := split_cols u v x 0 0 A B (N-B)
  rw [Nat.add_sub_of_le ha] at r
  rw [Nat.add_sub_of_le hb] at s
  unfold shortfall
  omega

private theorem item (f : Nat → Nat) (hi : i < A) : f (j+i) ≤ total f j A := by
  rw [show A = i+((A-i-1)+1) by omega,total_add,total]
  omega

private theorem no_item (f : Nat → Nat) (h : ∀ i < A, f i = 0) : total f 0 A = 0 := by
  induction A with
  | zero => rfl
  | succ A ih =>
    rw [total_add _ _ A 1,total,total,Nat.zero_add,h _ (by omega),ih (fun i hi => h i (by omega))]

theorem shortfall_zero (g : Star u v) : shortfall u v x N = 0 ↔ Perfect u v x N := by
  constructor
  · intro h i j hi hj
    have b := Nat.le_trans (item (defect u v x i) (j := 0) hj)
      (show total (defect u v x i) 0 N ≤ shortfall u v x N by
        simpa only [Nat.zero_add,shortfall,loss] using
          item (fun a => total (defect u v x a) 0 N) (j := 0) hi)
    rw [Nat.zero_add,h] at b
    unfold defect at b
    have := ten_max g (place x i j)
    omega
  · intro perf
    unfold shortfall loss
    apply no_item
    intro i hi
    apply no_item
    intro j hj
    simp [defect,perf _ _ hi hj]

private theorem shift (x i j a b : Nat) :
    place (place x i j) a b = place x (i+a) (j+b) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

def Missing (u v K : Nat) := ∀ x, 0 < x → ¬ Perfect u v x K

private theorem Missing.positive (h : Missing u v K) (g : Star u v) (hx : 0 < x)
    (i j : Nat) : 1 ≤ loss u v x i j K K := by
  apply Nat.pos_of_ne_zero
  intro zero
  apply h _ (pos hx i j)
  intro a b ha hb
  have bound := Nat.le_trans (item (defect u v x (i+a)) (j := j) hb)
    (item (fun y => total (defect u v x y) j K) (j := i) ha)
  change defect u v x (i+a) (j+b) ≤ loss u v x i j K K at bound
  rw [zero] at bound
  rw [shift]
  have := ten_max g (place x (i+a) (j+b))
  unfold defect at bound
  omega

private theorem Missing.strip (h : Missing u v K) (g : Star u v) (hx : 0 < x)
    (i j B : Nat) : B ≤ loss u v x i j K (K*B) := by
  induction B with
  | zero => exact Nat.zero_le _
  | succ B ih =>
    rw [Nat.mul_succ,split_cols]
    exact Nat.add_le_add ih (h.positive g hx _ _)

theorem Missing.rectangle (h : Missing u v K) (g : Star u v) (hx : 0 < x)
    (i j A B : Nat) : A*B ≤ loss u v x i j (K*A) (K*B) := by
  induction A with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ A ih =>
    rw [Nat.succ_mul,Nat.mul_succ,split_rows]
    exact Nat.add_le_add ih (h.strip g hx _ _ _)

/-- Each disjoint K by K square contributes at least one deficit. -/
theorem Missing.gap (h : Missing u v K) (g : Star u v) (hx : 0 < x) (N : Nat) :
    (N/K)^2 ≤ shortfall u v x N := by
  have lo : K*(N/K) ≤ N := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  rw [Nat.pow_two]
  exact Nat.le_trans (h.rectangle g hx 0 0 _ _) (sub lo lo)

theorem Missing.fraction (h : Missing u v K) (g : Star u v) (hx : 0 < x)
    (hk : 0 < K) (large : K ≤ N) :
    N^2 ≤ (2*K)^2 * shortfall u v x N := by
  have d := Nat.div_pos large hk
  have small : N < (N/K+1)*K := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  have le : N ≤ 2*K*(N/K) := by
    rw [show 2*K*(N/K) = (2*(N/K))*K by ac_rfl]
    exact Nat.le_trans (Nat.le_of_lt small) (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_trans (Nat.pow_le_pow_left le 2)
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (h.gap g hx N)

/-- Shortfall of arbitrarily small relative size on arbitrarily large
squares. Both the initial multiplier x and the size N may vary. -/
def NearMax (u v : Nat) := ∀ C M : Nat, ∃ x N, 0 < x ∧ M ≤ N ∧
  C*shortfall u v x N < N^2

theorem near_iff_squares (g : Star u v) : NearMax u v ↔ Squares u v := by
  constructor
  · intro h K
    by_cases zero : K = 0
    · exact ⟨1,by decide,fun _ _ hi _ => False.elim (by omega)⟩
    apply Classical.byContradiction
    intro no
    have miss : Missing u v K := fun x hx perf => no ⟨x,hx,perf⟩
    obtain ⟨x,N,hx,large,lt⟩ := h ((2*K)^2) K
    exact Nat.not_lt_of_ge (miss.fraction g hx (by omega) large) lt
  · intro squares C M
    obtain ⟨x,hx,perf⟩ := squares (M+1)
    refine ⟨x,M+1,hx,by omega,?_⟩
    rw [(shortfall_zero g).mpr perf,Nat.mul_zero]
    exact Nat.pow_pos (by omega)

theorem near_iff (g : Star u v) : NearMax u v ↔ OffsetGrid.Unbounded u v := by
  rw [near_iff_squares g,squares_iff g]

/-- A uniform convergence bound supplies an explicit gap at every
initial multiplier, with K growing only logarithmically in c. -/
theorem uniform_gap (g : Star u v) (hc : PaperBound u v c)
    (hk : c+44 ≤ 15*2^k) (hx : 0 < x) (N : Nat) :
    (N/(k+6))^2 ≤ shortfall u v x N := by
  have miss : Missing u v (k+6) := by
    intro a ha perf
    have h := SlidingGrid.lower g (perf.box g ha) hc
    split at h <;> omega
  exact miss.gap g hx N

/-- An automaton forces a quantitative deficit even without
a hypothesis on convergence. -/
theorem machine_gap (g : Star u v) (hb : 1 < b)
    (M : Complexity.DigitMachine b N (value u v)) (hk : GrowthWeight.limit b N ≤ 2^k)
    (hx : 0 < x) (L : Nat) : (L/(k+6))^2 ≤ shortfall u v x L := by
  have miss : Missing u v (k+6) := by
    intro a ha perf
    obtain ⟨y,w⟩ := perf.weight g ha
    exact Nat.not_lt_of_ge (Nat.le_trans hk w) (GrowthWeight.weight_lt_of_machine g hb M y)
  exact miss.gap g hx L

theorem near_consequences (g : Star u v) (h : NearMax u v) :
    (¬ ∃ c, PaperBound u v c) ∧ (∀ W, W^2 ≤ 540^2 * Complexity.factorCount u v W) ∧
      ∀ b, 1 < b → ¬ Complexity.Automatic b (value u v) :=
  consequences g ((near_iff_squares g).mp h)

end IMark.Long.GrowthSquare
