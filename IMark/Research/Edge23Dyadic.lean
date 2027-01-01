import IMark.Research.Edge23Forward

/-!
# Large relative drops land just below a power of two

Let w be the projection weight of the second game. If
w(n−5)+2 > 74·(w(n)+1), then every optimal exact zero quotient of n
uses at most one factor of three. Consequently w(n)+1 is a power
of two. Increasing the ratio threshold by a factor of 3^k forces
further ternary divisibility of n.

The key step is upward propagation. A losing exact quotient m
with enough weight immediately to its left supplies a pair of
left neighbours. These propagate through 3m, 9m, … back to the
row n/2^a. That row, its half or its third is losing. The cheapest
of these options excludes having used two or more exact thirds.
-/

namespace IMark.Long.Edge23

open OffsetGrid Multiples

variable {n m a b i k : Nat}

def Steep (n : Nat) := 74*(weight 2 3 n+1) < W n+2

theorem Pair.up (p : Pair n) (hw : 73 ≤ W (3*n)) : Pair (3*n) := by
  have e := p.even
  have top : L (3*n) := (left (by omega : 36 ≤ W (3*n)) (by omega)).mpr
    (by rw [show 3*n/3 = n by omega];exact p.first)
  have lower := half_weight hw (by omega)
  refine ⟨by omega,top,(left lower (by omega)).mpr ?_⟩
  rw [show 3*n/2/3 = n/2 by omega]
  exact p.second

theorem climb (z : Z m) (hw : 37*3^b < W (3^b*m)+2) :
    Pair (3^b*m) ∧ 3 ∣ 3^b*m ∧ 36 ≤ W (3^b*m) := by
  induction b with
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at hw ⊢
    have h := (centre (by omega : 36 ≤ W m)).mp z
    exact ⟨h.1,h.2.1,by omega⟩
  | succ b ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 3 (3^b) m] at hw ⊢
    have one := Nat.pow_pos (n := b) (by decide : 0 < 3)
    have le := triple_le (3^b*m)
    exact ⟨(ih (by omega)).1.up (by omega),Nat.dvd_mul_right _ _,by omega⟩

/-- Every pair on an aligned row supplies an optimal-cost candidate
using at most one more division after the dyadic prefix. -/
theorem Pair.short (p : Pair n) (div : 3 ∣ n) (hw : 36 ≤ W n) (a : Nat) :
    2*weight 2 3 (2^a*n)+2 ≤ 4*2^a := by
  have ev := p.even
  by_cases h : Z (n/2)
  · have u := entry_bound h (a+1) 0
    rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one,Nat.pow_succ,Nat.mul_assoc,
      Nat.mul_div_cancel' (by omega : 2 ∣ n)] at u
    omega
  by_cases t : Z (n/3)
  · have u := entry_bound t a 1
    rw [Nat.pow_one,Nat.mul_div_cancel' div] at u
    omega
  have u := entry_bound ((centre hw).mpr ⟨p,div,h,t⟩) a 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.mul_one] at u
  omega

theorem Entry.at_top (e : Entry n a b m) (h : Steep n) :
    Pair (3^b*m) ∧ 3 ∣ 3^b*m ∧ 36 ≤ W (3^b*m) := by
  apply climb e.zero
  have upper := smooth_le (3^b*m) a 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul,← e.atPoint] at upper
  unfold Steep at h
  rw [show 74*(weight 2 3 n+1) = 37*(2*weight 2 3 n+2) by omega,e.cost] at h
  apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
  rw [Nat.mul_left_comm]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (Nat.lt_of_lt_of_le h upper)

/-- Applies to every optimal entry, independently of tie breaking. -/
theorem Entry.shallow (e : Entry n a b m) (h : Steep n) : b ≤ 1 := by
  obtain ⟨p,d,hw⟩ := e.at_top h
  have small := p.short d hw a
  rw [← e.atPoint,e.cost] at small
  apply Nat.le_of_not_gt
  intro big
  have le := Nat.mul_le_mul_left (2^a) (Nat.pow_le_pow_right (by decide : 0 < 3)
    (show 2 ≤ b by omega))
  have := Nat.pow_pos (n := a) (by decide : 0 < 2)
  omega

theorem Entry.dyadic (e : Entry n a b m) (h : Steep n) :
    weight 2 3 n+1 = 2^(a+b) := by
  have le := e.shallow h
  have cost := e.cost
  rcases (by omega : b=0 ∨ b=1) with rfl|rfl
  · rw [Nat.pow_zero,Nat.mul_one,← Nat.two_mul] at cost
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [Nat.mul_succ,cost,Nat.add_zero a])
  rw [Nat.pow_one] at cost
  rw [Nat.pow_succ]
  omega

theorem Steep.entry (h : Steep n) : ∃ a b m, Entry n a b m := by
  unfold Steep at h
  have sz := large (n := n) (by omega)
  exact Edge23.entry (by omega) (by omega)

/-- The new weight determines the total number of divisions exactly. -/
theorem dyadic (h : Steep n) : ∃ i, weight 2 3 n+1 = 2^i := by
  obtain ⟨a,b,m,e⟩ := h.entry
  exact ⟨_,e.dyadic h⟩

/-- Increasing the ratio by 3^k forces k+1 exact thirds in
the row just after the dyadic part of every optimal entry. -/
theorem Entry.levels (e : Entry n a b m)
    (high : 74*3^k*(weight 2 3 n+1) < W n+2) :
    4*3^(k+1) ∣ 3^b*m ∧ Pair (3^b*m/3^(k+1)) := by
  have big : Steep n := by
    have p := Nat.pow_pos (n := k) (by decide : 0 < 3)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ p)) high
  have pair := (e.at_top big).1
  have upper := smooth_le (3^b*m) a 0
  rw [Nat.pow_zero,Nat.one_mul,Nat.one_mul,← e.atPoint] at upper
  have lo : 2^a ≤ weight 2 3 n+1 := by
    rw [e.dyadic big]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have enough : 74*3^k < W (3^b*m)+2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2^a)
    rw [Nat.mul_comm (2^a) (74*3^k)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ lo) (Nat.lt_of_lt_of_le high upper)
  have pos := Nat.pow_pos (n := k) (by decide : 0 < 3)
  obtain ⟨d,p⟩ := pair.tower (k := k) (by omega)
  exact ⟨((by decide : Nat.Coprime 4 3).pow_right _).mul_dvd_of_dvd_of_dvd pair.even d,p⟩

theorem Entry.location (e : Entry n a b m)
    (high : 74*3^k*(weight 2 3 n+1) < W n+2) :
    2^(a+2)*3^(k+1) ∣ n := by
  have dv := (e.levels high).1
  rw [e.atPoint,Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_dvd_mul (Nat.dvd_refl _) dv

/-- The exponent of two in the new weight and the ternary
size of the drop are constrained at the same heap. -/
theorem shape (high : 74*3^k*(weight 2 3 n+1) < W n+2) :
    ∃ i, weight 2 3 n+1 = 2^i ∧ 2^(i+1)*3^(k+1) ∣ n := by
  have big : Steep n := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 3)))) high
  obtain ⟨a,b,m,e⟩ := big.entry
  have := e.shallow big
  exact ⟨_,e.dyadic big,Nat.dvd_trans (Nat.mul_dvd_mul
    (Nat.pow_dvd_pow 2 (by omega : a+b+1 ≤ a+2)) (Nat.dvd_refl _)) (e.location high)⟩

/-- In particular the new weight plus one times six divides n. -/
theorem Steep.location (h : Steep n) : 6*(weight 2 3 n+1) ∣ n := by
  obtain ⟨i,eq,dv⟩ := shape (k := 0) (by simpa [Steep] using h : 74*3^0*(weight 2 3 n+1) < W n+2)
  rw [eq,show 6*2^i = 2^(i+1)*3^(0+1) by rw [Nat.pow_succ];omega]
  exact dv

end IMark.Long.Edge23
