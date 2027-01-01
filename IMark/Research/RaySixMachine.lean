import IMark.Research.RayAutomatic

/-!
# Base-six outcome machine for the game with steps 3 and 15

The digit table has 29 states including a separate zero state. Entry
6q+d occupies five bits, low entry first. A set bit in the output mask
means losing. For the inductive certificate it suffices to keep four
consecutive states and the states at the half and the third. The last
two fields record the carry and whether any subtraction underflows.
-/

namespace IMark.Long.SixWaves.Digits

def delta : Nat := 0x37a5b715deaade577acb70bbdaad6677aab719deaade677a5b70bbdaad6667218e349c86388e72a0e239ca8388e0f7358bdeb2d62f7aab58bdeaade2f7acb715bdaad62d4941cc831cc831cc83a0c6320e831cc83a0c6290649d27218e349c86388e0f7358b52507318a418820

def tick (q d : Nat) := (delta >>> (5*(6*q+d))) % 32
def loss (q : Nat) := (0x1b9b1463 : Nat).testBit q

def state (n : Nat) : Nat :=
  if n=0 then 0 else tick (state (n/6)) (n%6)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem start : state 0=0 := by rw [state,ite_eq_left rfl]

theorem update (n : Nat) {d : Nat} (hd : d < 6) :
    state (6*n+d) = tick (state n) d := by
  by_cases zero : 6*n+d=0
  · rw [zero,show n=0 by omega,show d=0 by omega,start]
    decide +kernel
  rw [state,ite_eq_right zero,show (6*n+d)/6=n by omega,show (6*n+d)%6=d by omega]

structure Row where
  now : Nat
  one : Nat
  two : Nat
  three : Nat
  half : Nat
  third : Nat
  digit : Nat
  cap : Nat
deriving DecidableEq

def row (n : Nat) : Row :=
  ⟨state n,state (n-1),state (n-2),state (n-3),state (n/2),state (n/3),n%6,min n 3⟩

def Row.back (s : Row) (d i : Nat) :=
  if i ≤ d then tick s.now (d-i)
  else if s.cap=0 then 0 else tick s.one (6+d-i)

def Row.fifteen (s : Row) (d : Nat) :=
  if 3 ≤ d then tick s.two (d-3) else tick s.three (d+3)

def Row.child (s : Row) (d : Nat) : Row :=
  ⟨tick s.now d,s.back d 1,s.back d 2,s.back d 3,
   tick s.half (3*(s.digit%2)+d/2),tick s.third (2*(s.digit%3)+d/3),
   d,min (6*s.cap+d) 3⟩

def Row.valid (s : Row) (d : Nat) : Bool :=
  let c := s.child d
  let n := 6*s.cap+d
  loss c.now == !((decide (3 ≤ n) && loss c.three) ||
    (decide (15 ≤ n) && loss (s.fifteen d)) ||
    (decide (0 < n ∧ d%2=0) && loss c.half) ||
    (decide (0 < n ∧ d%3=0) && loss c.third))

variable {d i n : Nat}

private theorem back (hd : d < 6) (hi : i ≤ 3) :
    (row n).back d i = state (6*n+d-i) := by
  unfold Row.back
  split
  · rw [show 6*n+d-i=6*n+(d-i) by omega,update _ (by omega)]
    rfl
  split <;> simp only [row] at *
  · rw [show 6*n+d-i=0 by omega,start]
  rw [show 6*n+d-i=6*(n-1)+(6+d-i) by omega,update _ (by omega)]

private theorem fifteen (hd : d < 6) (large : 15 ≤ 6*n+d) :
    (row n).fifteen d = state (6*n+d-15) := by
  unfold Row.fifteen
  simp only [row]
  split
  · rw [show 6*n+d-15=6*(n-2)+(d-3) by omega,update _ (by omega)]
  rw [show 6*n+d-15=6*(n-3)+(d+3) by omega,update _ (by omega)]

theorem child (n : Nat) (hd : d < 6) : (row n).child d = row (6*n+d) := by
  unfold Row.child
  rw [back hd (by decide),back hd (by decide),back hd (by decide)]
  have h₂ : tick (state (n/2)) (3*(n%6%2)+d/2) = state ((6*n+d)/2) := by
    rw [show (6*n+d)/2=6*(n/2)+(3*(n%6%2)+d/2) by omega,update _ (by omega)]
  have h₃ : tick (state (n/3)) (2*(n%6%3)+d/3) = state ((6*n+d)/3) := by
    rw [show (6*n+d)/3=6*(n/3)+(2*(n%6%3)+d/3) by omega,update _ (by omega)]
  simp only [row,h₂,h₃,update n hd,show (6*n+d)%6=d by omega,
    show min (6*min n 3+d) 3=min (6*n+d) 3 by omega]

def Rule (m : Nat) : Prop :=
  loss (state m) = true ↔
    (3 ≤ m → loss (state (m-3)) ≠ true) ∧
    (15 ≤ m → loss (state (m-15)) ≠ true) ∧
    (0 < m → 2 ∣ m → loss (state (m/2)) ≠ true) ∧
    (0 < m → 3 ∣ m → loss (state (m/3)) ≠ true)

theorem sound (hd : d < 6) (h : (row n).valid d = true) : Rule (6*n+d) := by
  unfold Row.valid at h
  rw [child n hd] at h
  have eq : (15 ≤ 6*min n 3+d ∧ loss ((row n).fifteen d) = true) ↔
      (15 ≤ 6*n+d ∧ loss (state (6*n+d-15)) = true) := by
    by_cases big : 15 ≤ 6*n+d
    · rw [fifteen hd big,show (15 ≤ 6*min n 3+d) ↔ 15 ≤ 6*n+d by omega]
    exact iff_of_false (fun e => by omega) (fun e => by omega)
  have cap : (row n).cap=min n 3 := rfl
  rw [beq_iff_eq,Bool.eq_iff_iff] at h
  simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,cap,eq] at h
  simp only [row] at h
  unfold Rule
  have t : (3 ≤ 6*min n 3+d) ↔ 3 ≤ 6*n+d := by omega
  have l : (0 < 6*min n 3+d) ↔ 0 < 6*n+d := by omega
  have two : d%2=0 ↔ 2 ∣ 6*n+d := by omega
  have three : d%3=0 ↔ 3 ∣ 6*n+d := by omega
  grind only

end IMark.Long.SixWaves.Digits
