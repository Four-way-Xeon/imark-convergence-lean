import IMark.Research.GrowthSamples

/-!
# Interpolating between consecutive powers of six

A local rule can fill the triangle 2^i 6^j x, i+j ≤ N, from only
the N+1 points 6^j x. The cost of exiting this triangle is different
in the two directions. Keeping the powers of two and three separate
gives a stronger weight estimate than an inscribed square.
-/

namespace IMark.Long.GrowthLadder

open OffsetGrid
open Rank (Star)

variable {u v n i j k x N c : Nat} {P : Nat → Prop}

/-- Both endpoints are included. -/
def Run (P : Nat → Prop) (x N : Nat) := ∀ j, j ≤ N → P (6^j*x)

def Arbitrary (P : Nat → Prop) := ∀ N, ∃ x, 0 < x ∧ Run P x N

structure Rule (u v : Nat) (P : Nat → Prop) : Prop where
  live : ∀ n, 3 ≤ n → 3 ∣ n → P n → value u v n ≠ 0
  step : ∀ n, 3 ≤ n → 3 ∣ n → P n → P (6*n) → P (2*n)

def vertex (x i j : Nat) := 2^i*(6^j*x)

theorem two (x i j : Nat) : vertex x (i+1) j = 2*vertex x i j := by
  unfold vertex
  rw [Nat.pow_succ]
  ac_rfl

theorem six (x i j : Nat) : vertex x i (j+1) = 6*vertex x i j := by
  unfold vertex
  rw [Nat.pow_succ]
  ac_rfl

theorem large (x i j : Nat) : x ≤ vertex x i j :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))

theorem div3 (hd : 3 ∣ x) (i j : Nat) : 3 ∣ vertex x i j :=
  Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd hd _) _

theorem Run.shift (h : Run P x (N+1)) : Run P (6*x) N := by
  intro j hi
  rw [← Nat.mul_assoc,← Nat.pow_succ]
  exact h _ (by omega)

theorem Rule.fill (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x)
    (h : Run P x N) (le : i+j ≤ N) : P (vertex x i j) := by
  induction i generalizing j with
  | zero => simpa [vertex] using h j (by omega)
  | succ i ih =>
    have a := ih (j := j) (by omega)
    have b := ih (j := j+1) (by omega)
    rw [six] at b
    rw [two]
    exact r.step _ (Nat.le_trans hx (large _ _ _)) (div3 hd _ _) a b

/-- The shallowest multiplication cost governs the resulting weight.
At a division by three, the first coordinate increases by one. -/
theorem Rule.weight (r : Rule u v P) (hx : 3 ≤ x) (hd : 3 ∣ x)
    (h : Run P x N) (le : i+j ≤ N) :
    3*min (2^i) (3^j) ≤ 2*OffsetGrid.weight u v (vertex x i j)+1 := by
  have nz (a b : Nat) (hab : a+b ≤ N) : value u v (vertex x a b) ≠ 0 :=
    r.live _ (Nat.le_trans hx (large _ _ _)) (div3 hd _ _) (r.fill hx hd h hab)
  induction j generalizing i with
  | zero =>
    have := weight_pos.mpr (nz i 0 le)
    rw [Nat.pow_zero]
    omega
  | succ j ih =>
    induction i with
    | zero =>
      have := weight_pos.mpr (nz 0 (j+1) le)
      rw [Nat.pow_zero]
      omega
    | succ i prev =>
      have a := prev (by omega)
      have b := ih (i := i+1+1) (by omega)
      have h₂ := two x i (j+1)
      have h₃ : vertex x (i+1) (j+1) = 3*vertex x (i+1+1) j := by
        rw [six,two x (i+1) j]
        omega
      rw [weight_eq (nz _ _ le),half_exact (by omega),third_exact (by omega),
        show vertex x (i+1) (j+1)/2 = vertex x i (j+1) by omega,
        show vertex x (i+1) (j+1)/3 = vertex x (i+1+1) j by omega]
      rw [Nat.pow_succ 2 (i+1),Nat.pow_succ 2 i] at b
      rw [Nat.pow_succ 3 j] at a
      rw [Nat.pow_succ 2 i,Nat.pow_succ 3 j]
      omega

theorem Rule.lower (r : Rule u v P) (g : Star u v) (hx : 6 ≤ x) (hd : 3 ∣ x)
    (h : Run P x N) (le : i+j ≤ N) (bound : PaperBound u v c) :
    5*((3*min (2^i) (3^j)-2)/2)+v ≤ c := by
  have w := r.weight (by omega) hd h le
  have s : v ≤ 4 := by unfold Star at g; omega
  have p : 0 < 2^i := Nat.pow_pos (by decide)
  have q : 0 < 3^j := Nat.pow_pos (by decide)
  have size : 5*((3*min (2^i) (3^j)-2)/2)+v ≤ vertex x i j+1 := by
    cases j with
    | zero => rw [Nat.pow_zero]; have := large x i 0; omega
    | succ j =>
      have e := Nat.mul_le_mul_left (2^i) (Nat.le_trans hx
        (Nat.le_mul_of_pos_left x (Nat.pow_pos (n := j) (by decide : 0 < 6))))
      rw [six]
      unfold vertex
      omega
  rw [Nat.mul_comm 5] at size ⊢
  exact OffsetGrid.bound g.pos.1 g.pos.2 (by unfold Star at g; omega) bound (by omega) size

theorem Rule.unbounded (r : Rule u v P) (h : Arbitrary P) : OffsetGrid.Unbounded u v := by
  intro k
  obtain ⟨x,hx,run⟩ := h (k+1+(k+1)+1)
  have e := r.weight (show 3 ≤ 6*x by omega) (by omega) run.shift
    (i := k+1) (j := k+1) (by omega)
  have a := Nat.lt_pow_self (n := k+1) (a := 2) (by decide)
  have b := Nat.lt_pow_self (n := k+1) (a := 3) (by decide)
  exact ⟨vertex (6*x) (k+1) (k+1),by omega⟩

end IMark.Long.GrowthLadder
