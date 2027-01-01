import IMark.Research.RayOneMissing

/-!
# Clocks for a consecutive subtraction interval and a single divisor

Let S = {1,...,t-1}, t ≥ 3, and D = {d} with d ≡ 1 (mod t).
This is the parameter family in Friman and Nivasch, "Some i-Mark games",
Theorem 1 (arXiv:2007.00721). We will derive its true score pattern
from the mex equations, then study synchronization of arbitrary guesses.
-/

namespace IMark.Driven.IntervalSteps

structure Clock (R : Rules) (t d : Nat) : Prop extends Interval R t where
  size : 3 ≤ t
  singleton : R.D = [d]
  residue : d%t = 1

namespace Clock

variable {R : Rules} {t d i m n r x y : Nat}

theorem large (c : Clock R t d) : t < d := by
  have h : 1 < d := R.divs _ (by rw [c.singleton];simp)
  rcases Nat.lt_trichotomy t d with l|e|l
  · exact l
  · have := c.residue
    rw [e,Nat.mod_self] at this
    contradiction
  · have p := c.residue
    rw [Nat.mod_eq_of_lt l] at p
    omega

theorem width (c : Clock R t d) : R.w+1=t := by
  have := c.size
  have h := (c.steps R.w).mp R.largest
  have g := (R.steps_le (t-1) ((c.steps (t-1)).mpr ⟨by omega,by omega⟩)).2
  omega

theorem mod_mul (c : Clock R t d) (n : Nat) : (d*n)%t = n%t := by
  rw [Nat.mul_mod,c.residue,Nat.one_mul,Nat.mod_mod]

/-- Two exceptional heaps in each generation. -/
def alpha (d : Nat) : Nat → Nat
  | 0 => d
  | i+1 => d*(alpha d i+1)

def beta (t d : Nat) : Nat → Nat
  | 0 => d*t
  | i+1 => d*(beta t d i+1)

/-- The first ordinary interval starts at this heap, including heap zero. -/
def start (t d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => beta t d i+1

theorem lower (_c : Clock R t d) (i : Nat) : d ≤ alpha d i := by
  cases i with
  | zero => exact Nat.le_refl _
  | succ i =>
    rw [alpha]
    exact Nat.le_mul_of_pos_right d (by omega)

theorem widthB (c : Clock R t d) (i : Nat) : alpha d i+2*t ≤ beta t d i := by
  have h := c.size
  have k := c.large
  induction i with
  | zero =>
    rw [alpha,beta]
    have p := Nat.mul_le_mul_left d h
    omega
  | succ i ih =>
    rw [alpha,beta]
    have z := Nat.mul_le_mul_left d (show alpha d i+1+2*t ≤ beta t d i+1 by omega)
    rw [Nat.mul_add d (alpha d i+1)] at z
    have := Nat.le_mul_of_pos_left (2*t) (by omega : 0 < d)
    omega

theorem widthA (c : Clock R t d) (i : Nat) : start t d i+t+1 ≤ alpha d i := by
  have h := c.size
  have k := c.large
  cases i with
  | zero => rw [start,alpha]; omega
  | succ i =>
    rw [start,alpha]
    induction i with
    | zero =>
      rw [beta,alpha]
      have q := Nat.mul_le_mul_left d (show t+2 ≤ d+1 by omega)
      rw [Nat.mul_add] at q
      omega
    | succ i ih =>
      rw [beta,alpha]
      have q := Nat.mul_le_mul_left d (show beta t d i+1+2 ≤ d*(alpha d i+1)+1 by omega)
      rw [Nat.mul_add d (beta t d i+1)] at q
      omega

theorem grows (c : Clock R t d) (i : Nat) : start t d i+t+1 < start t d (i+1) := by
  have := c.widthA i
  have := c.widthB i
  rw [start]
  omega

theorem late (c : Clock R t d) (i : Nat) : i ≤ start t d i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have := c.grows i
    omega

/-- Cancel an equal phase shift in two residues. -/
theorem cancel {a b k : Nat} (h : (a+k)%t=(b+k)%t) : a%t=b%t := by
  by_cases ht : t=0
  · simp [ht] at h ⊢
    exact h
  have hk := Nat.le_mul_of_pos_left k (Nat.pos_of_ne_zero ht)
  have q : (a+k+(t*k-k))%t=(b+k+(t*k-k))%t := by
    rw [Nat.add_mod,h,← Nat.add_mod]
  rw [Nat.add_assoc,Nat.add_sub_of_le hk,Nat.add_mul_mod_self_left,
    Nat.add_assoc,Nat.add_sub_of_le hk,Nat.add_mul_mod_self_left] at q
  exact q

/-- If x and y have the same remainder then subtracting congruent
baselines preserves the remainder, provided neither subtraction clips. -/
theorem sub_mod {a b : Nat} (hx : a ≤ x) (hy : b ≤ y)
    (h : x%t = y%t) (g : a%t = b%t) : (x-a)%t=(y-b)%t := by
  have e : (x+b)%t = (y+a)%t := by rw [Nat.add_mod,h,← g,← Nat.add_mod]
  rw [show x+b=(x-a)+(a+b) by omega, show y+a=(y-b)+(a+b) by omega] at e
  exact cancel e

theorem step_mod (c : Clock R t d) (i : Nat) :
    (beta t d i)%t=(start t d i)%t := by
  cases i with
  | zero => rw [beta,start,Nat.mul_mod_left,Nat.zero_mod]
  | succ i => rw [beta,start,c.mod_mul]

theorem alpha_mod (c : Clock R t d) (i : Nat) :
    (alpha d i)%t=(start t d i+1)%t := by
  have ht := c.gt
  induction i with
  | zero => rw [alpha,start,c.residue,Nat.zero_add,Nat.mod_eq_of_lt ht]
  | succ i ih =>
    rw [alpha,c.mod_mul,start,Nat.add_mod,ih]
    rw [Nat.add_mod (beta t d i+1) 1]
    rw [Nat.add_mod (beta t d i) 1, c.step_mod]
    rw [Nat.add_mod (start t d i) 1]

/-- A representative of each other phase among the previous t−1 places. -/
theorem previous (h : t ≤ n) (hr : r < t) (hne : n%t ≠ r) :
    ∃ x, 0 < x ∧ x < n ∧ n < x+t ∧ x%t=r := by
  have e := Nat.div_add_mod n t
  have s := Nat.mod_lt n (by omega : 0<t)
  by_cases lo : r < n%t
  · refine ⟨r+t*(n/t),by omega,by omega,by omega,?_⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  let k := n/t-1
  have hi : 1 ≤ n/t := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using h)
  have eq : t*(n/t)=t*k+t := by
    rw [← Nat.mul_succ, show k.succ = n/t by unfold k;omega]
  refine ⟨r+t*k,by omega,by omega,by omega,?_⟩
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]

theorem phase_ne (lt : x < y) (gap : y < x+t) : x%t ≠ y%t := by
  intro e
  have h := Nat.div_add_mod x t
  have g := Nat.div_add_mod y t
  have d : x/t < y/t := by
    by_cases l : y/t ≤ x/t
    · have := Nat.mul_le_mul_left t l;omega
    omega
  have j := Nat.mul_le_mul_left t d
  rw [Nat.mul_succ] at j
  omega

/-- The right block uses the transposition of 0 and t−1. -/
def swap (t r : Nat) := if r=0 then t-1 else if r+1=t then 0 else r

theorem swap_lt (hr : r<t) : swap t r < t := by unfold swap;repeat' first | omega | split

theorem swap_swap (hr : r<t) : swap t (swap t r)=r := by
  unfold swap
  repeat' first | omega | split

theorem swap_ne (hx : x<t) (hy : y<t) (hne : x ≠ y) : swap t x ≠ swap t y := by
  intro e
  have := congrArg (swap t) e
  rw [swap_swap hx,swap_swap hy] at this
  exact hne this

theorem left_end (c : Clock R t d) (i : Nat) :
    (alpha d i-start t d i)%t = 1 := by
  have := c.widthA i
  have ht := c.gt
  have a := sub_mod (show start t d i ≤ alpha d i by omega)
    (show start t d i ≤ start t d i+1 by omega) (c.alpha_mod i) rfl
  simpa [Nat.mod_eq_of_lt ht] using a

theorem right_end (c : Clock R t d) (i : Nat) :
    (beta t d i-alpha d i)%t = t-1 := by
  have ht := c.gt
  have := c.widthB i
  refine Eq.trans (b := (t-1)%t) ?_ (Nat.mod_eq_of_lt (by omega))
  apply cancel (k := 1+alpha d i)
  rw [show beta t d i-alpha d i+(1+alpha d i)=beta t d i+1 by omega,
    show t-1+(1+alpha d i)=alpha d i+t by omega,Nat.add_mod_right,
    Nat.add_mod,c.step_mod,← Nat.add_mod,c.alpha_mod]


end Clock

end IMark.Driven.IntervalSteps
