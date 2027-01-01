import IMark.Research.FifthStairModel

/-!
# Locating a start in the first staircase

For the formula with subtraction set {1,4}, the two alternating markers
are x(h) and y(h). Successive levels are obtained by the same affine
map. The evaluator skips complete levels and uses no table of game
values. These deductions require d ≥ 6 and the staircase formula.
-/

namespace IMark.Driven.Fifth.Stair.First

def x (d h : Nat) := stone d 1 2 h
def y (d h : Nat) := stone d 1 5 h

def wide (d : Nat) := 6*d+6
def narrow (d : Nat) := 5*d+4

theorem x_zero (d : Nat) : x d 0 = d*(d*2+1) := rfl
theorem y_zero (d : Nat) : y d 0 = d*(d*5+1) := rfl
theorem x_step (d h : Nat) : x d (h+1) = d*(x d h+1) := rfl
theorem y_step (d h : Nat) : y d (h+1) = d*(y d h+1) := rfl

variable {d : Nat} {F : Nat → Nat}

theorem spacing (hd : 6 ≤ d) (h : Nat) :
    x d h+(d+6) ≤ y d h ∧ y d h+(d+6) ≤ x d (h+1) := by
  induction h with
  | zero =>
    rw [x_step,x_zero,y_zero]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
    grind
  | succ h ih =>
    have lo := Nat.mul_le_mul_left d ih.1
    have hi := Nat.mul_le_mul_left d ih.2
    have grow := Nat.le_mul_of_pos_left (d+6) (by omega : 0 < d)
    rw [Nat.mul_add] at lo hi
    rw [x_step d (h+1),x_step d h,y_step d h]
    rw [x_step d h] at hi
    simp only [Nat.mul_add,Nat.mul_one] at hi ⊢
    omega

theorem cofinal (hd : 6 ≤ d) (h : Nat) : h+wide d ≤ x d h := by
  induction h with
  | zero =>
    rw [x_zero]
    unfold wide
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hd
    grind
  | succ h ih =>
    obtain ⟨_,_⟩ := spacing hd h
    omega

inductive Adjacent (d : Nat) : Nat → Nat → Prop
  | first (h : Nat) : Adjacent d (x d h) (y d h)
  | second (h : Nat) : Adjacent d (y d h) (x d (h+1))

theorem Adjacent.span {l r : Nat} (edge : Adjacent d l r) (form : Formula14 d F) :
    Span14 d l r F := by
  cases edge with
  | first h => exact (form.2 h).1
  | second h => exact (form.2 h).2

theorem Adjacent.gap {l r : Nat} (edge : Adjacent d l r) (hd : 6 ≤ d) :
    l+(d+6) ≤ r := by
  cases edge with
  | first h => exact (spacing hd h).1
  | second h => exact (spacing hd h).2

/-- First advance the two markers together. At the final level the
middle marker determines the correct half. The strict growth check
makes the recursion total even for unused small parameters. -/
def locate (d t l r : Nat) : Nat × Nat :=
  let z := d*(l+1)
  if l < z ∧ z < t then locate d t z (d*(r+1))
  else if t ≤ r then (l,r) else (r,z)
termination_by t-l
decreasing_by omega

theorem locate_spec (hd : 6 ≤ d) (t h : Nat) (after : x d h < t) :
    let pair := locate d t (x d h) (y d h)
    Adjacent d pair.1 pair.2 ∧ pair.1 < t ∧ t ≤ pair.2 := by
  have gap := spacing hd h
  rw [locate]
  dsimp only
  rw [← x_step,← y_step]
  split
  · next more => exact locate_spec hd t (h+1) more.2
  split
  · next before => exact ⟨.first h,after,before⟩
  next late => exact ⟨.second h,by dsimp;omega,by dsimp;omega⟩
termination_by t - x d h
decreasing_by omega

theorem cover (hd : 6 ≤ d) (a : Nat) :
    a+wide d ≤ x d 0 ∨
      ∃ l r, Adjacent d l r ∧ l < a+wide d ∧ a+wide d ≤ r := by
  by_cases early : a+wide d ≤ x d 0
  · exact .inl early
  exact .inr ⟨_,_,locate_spec hd (a+wide d) 0 (by omega)⟩

/-- Evaluate the delay in the formula. The first plateau
and the two parts of every later step include their boundary points. -/
def lookup (d a : Nat) : Nat :=
  if a+wide d ≤ x d 0 then x d 0+1-a
  else
    let pair := locate d (a+wide d) (x d 0) (y d 0)
    if a+narrow d ≤ pair.1 then pair.2-2-a else pair.2+1-a

theorem lookup_eq (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    lookup d a = F a := by
  unfold lookup
  split
  · next early =>
      have e : a+F a = x d 0+1 := form.1 a (by unfold wide at early; unfold x at early; omega)
      omega
  next late =>
    let pair := locate d (a+wide d) (x d 0) (y d 0)
    have h : Adjacent d pair.1 pair.2 ∧ pair.1 < a+wide d ∧ a+wide d ≤ pair.2 :=
      locate_spec hd _ 0 (by omega)
    have span := h.1.span form
    change (if a+narrow d ≤ pair.1 then pair.2-2-a else pair.2+1-a) = _
    obtain ⟨_,lo,hi⟩ := h
    unfold wide at lo hi
    unfold narrow
    split
    · next cond =>
        have := span.1 a (by omega) (by omega)
        omega
    next cond =>
      have := span.2 a (by omega) (by omega)
      omega

theorem unique (hd : 6 ≤ d) (form : Formula14 d F) : F = lookup d :=
  funext (fun a => (lookup_eq hd form a).symm)

end IMark.Driven.Fifth.Stair.First
