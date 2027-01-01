import IMark.Research.InverseGrid

/-!
# Winning at offset five in a reverse array

Offset t means t heaps to the left of the centre. If every row is winning
at offset five, then every positive multiple of five is winning. In the
first game this extends to zero as well. In the second game the only free
positive offsets are 1, 2, 3, controlled by a mark constant along each
ternary line. All local deductions below use the equation at the displayed
offsets, without any realizability hypothesis.
-/

namespace IMark.Long.Inverse.Quiet

open Rank

abbrev Clear (X : Plane) := ∀ i j, X i j 0 = false

def ordinary (u t : Nat) := decide (t%5 = u ∨ t%5 = 5-u)

/-- Two consecutive dyadic exponents cannot both carry a left mark. -/
def Separated (s : Int → Bool) := ∀ i, s i = true → s (i-1) = false

def code (X : Plane) (i : Int) := X i 0 1

def word23 (s : Int → Bool) (i : Int) (t : Nat) : Bool :=
  if t = 1 then s i
  else if t = 2 then !s (i-1)
  else if t = 3 then !s i
  else ordinary 2 t

abbrev Five (X : Plane) := ∀ i j, X i j 5 = false

variable {u v t : Nat} {X : Plane}

theorem five_of_clear (g : Star u v) (h : Law u v X) (w : Clear X) : Five X := by
  intro i j
  have a := h i j 0
  have b := h i j u
  have c := h i j v
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp [Rule,gate,w] at a b c <;> grind

theorem multiples (g : Star u v) (h : Law u v X) (w : Five X)
    (t : Nat) (pos : 0 < t) (d : 5 ∣ t) (i j : Int) : X i j t = false := by
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    by_cases e : t = 5
    · rw [e]
      exact w i j
    have prev := ih (t-5) (by omega) (by omega) (by omega) i j
    have empty : gate X i j (t-5) = false := by
      simp only [gate, Bool.or_eq_false_iff, Bool.and_eq_false_imp, decide_eq_true_eq]
      constructor
      · intro hd
        exact ih _ (by omega) (by omega) (by omega) _ _
      intro hd
      exact ih _ (by omega) (by omega) (by omega) _ _
    have a := h i j (t-5)
    have b := h i j (t-5+u)
    have c := h i j (t-5+v)
    have sum : u+v=5 := by rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
    unfold Rule at a b c
    rw [show t-5+u+v=t by omega] at b
    rw [show t-5+v+u=t by omega] at c
    grind

namespace Four

variable (h : Law 1 4 X) (w : Five X)
include h w

private theorem step (i j : Int) (a : X i j 2 = true) :
    X (i-1) j 2 = true ∧ X i j 7 = true ∧ X (i-1) j 7 = false := by
  have x := w i j
  have y := w (i-1) j
  have m := multiples (.inl ⟨rfl,rfl⟩) h w 10 (by decide) (by decide) i j
  have x00_2 := h i j 2
  have x00_3 := h i j 3
  have x00_4 := h i j 4
  have x00_5 := h i j 5
  have x00_6 := h i j 6
  have x00_7 := h i j 7
  have x00_9 := h i j 9
  have x00_10 := h i j 10
  have x00_14 := h i j 14
  have x10_1 := h (i-1) j 1
  have x10_2 := h (i-1) j 2
  have x01_1 := h i (j-1) 1
  simp [Rule, gate] at *
  grind

theorem clear : Clear X := by
  intro i j
  have b : X i j 2 = false := by
    cases e : X i j 2
    · rfl
    obtain ⟨r,_,s⟩ := step h w i j e
    exact (Bool.false_ne_true (s.symm.trans (step h w _ _ r).2.1)).elim
  have c := w i j
  have x := h i j 0
  have y := h i j 1
  simp [Rule,gate] at x y
  grind

end Four

namespace Four

variable (h : Law 1 4 X) (w : Clear X)
include h w

/-- A missing 1 forces 2 and 4 in this row and in the half row.
But 4 in this row excludes 2 in the half row. -/
private theorem near (i j : Int) :
    X i j 1 = true ∧ X i j 2 = false ∧ X i j 3 = false ∧ X i j 5 = false := by
  have one (a b : Int) : X a b 1 = true := by
    have x0 := h a b 0
    have x1 := h a b 1
    have x2 := h a b 2
    have x4 := h a b 4
    have y0 := h (a-1) b 0
    have y1 := h (a-1) b 1
    have y4 := h (a-1) b 4
    simp [Rule, gate, w] at x0 x1 x2 x4 y0 y1 y4
    grind
  have a := one i j
  have b := one i (j-1)
  have x1 := h i j 1
  have x3 := h i j 3
  simp [Rule, gate] at x1 x3
  grind

/-- If 6 were missing, 7 and 12 and 14 would all be present.
The same argument for the half row at 6 forces 7 there, contradicting 14. -/
private theorem six (i j : Int) : X i j 6 = true := by
  have step (a b : Int) (no : X a b 6 = false) :
      X a b 7 = true ∧ X (a-1) b 6 = false ∧ X (a-1) b 7 = false := by
    have r := near h w a b
    have s := near h w (a-1) b
    have d := near h w a (b-1)
    have x5 := h a b 5
    have x6 := h a b 6
    have x7 := h a b 7
    have x9 := h a b 9
    have x10 := h a b 10
    have x11 := h a b 11
    have x12 := h a b 12
    have x14 := h a b 14
    simp [Rule, gate] at x5 x6 x7 x9 x10 x11 x12 x14
    grind
  cases e : X i j 6
  · obtain ⟨_,r,s⟩ := step i j e
    exact (Bool.false_ne_true (s.symm.trans (step _ _ r).1)).elim
  · rfl

private theorem middle (i j : Int) :
    X i j 4 = true ∧ X i j 6 = true ∧ X i j 7 = false ∧ X i j 8 = false ∧
    X i j 9 = true ∧ X i j 10 = false ∧ X i j 11 = true ∧
    X i j 13 = false ∧ X i j 14 = true ∧ X i j 15 = false := by
  have a := near h w i j
  have b := near h w (i-1) j
  have c := near h w i (j-1)
  have e := six h w i j
  have f := six h w (i-1) j
  have g := six h w i (j-1)
  have x4 := h i j 4
  have x6 := h i j 6
  have x7 := h i j 7
  have x8 := h i j 8
  have x9 := h i j 9
  have x10 := h i j 10
  have x11 := h i j 11
  have x13 := h i j 13
  have x14 := h i j 14
  have x18 := h i j 18
  have y6 := h (i-1) j 6
  simp [Rule, gate] at x4 x6 x7 x8 x9 x10 x11 x13 x14 x18 y6
  grind

theorem head (i j : Int) (ht : t ≤ 15) : X i j t = ordinary 1 t := by
  have a := near h w i j
  have b := middle h w i j
  have c := middle h w i (j-1)
  have d := w i j
  have x12 := h i j 12
  simp [Rule, gate] at x12
  have step : X i j 12 = false := by grind
  obtain ⟨a1,a2,a3,a5⟩ := a
  obtain ⟨a4,a6,a7,a8,a9,a10,a11,a13,a14,a15⟩ := b
  have cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨
      t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ordinary, *]

end Four

namespace Three

variable (h : Law 2 3 X) (w : Five X)
include h w

private theorem c10 (i j : Int) : X i j 10 = false :=
  multiples (.inr ⟨rfl,rfl⟩) h w _ (by decide) (by decide) i j

private theorem c15 (i j : Int) : X i j 15 = false :=
  multiples (.inr ⟨rfl,rfl⟩) h w _ (by decide) (by decide) i j

private theorem c20 (i j : Int) : X i j 20 = false :=
  multiples (.inr ⟨rfl,rfl⟩) h w _ (by decide) (by decide) i j

private theorem c25 (i j : Int) : X i j 25 = false :=
  multiples (.inr ⟨rfl,rfl⟩) h w _ (by decide) (by decide) i j

private theorem c14 (i j : Int) : X i j 14 = false := by
  have a := c15 h w i j
  have b := w i (j-1)
  have c := c10 h w (i-1) j
  have x00_14 := h i j 14
  have x00_15 := h i j 15
  have x00_18 := h i j 18
  have x10_7 := h (i-1) j 7
  simp [Rule, gate] at *
  grind

private theorem c26 (i j : Int) : X i j 26 = false := by
  have a := c20 h w i j
  have b := c10 h w (i-1) j
  have c := c14 h w (i-1) j
  have x00_20 := h i j 20
  have x00_22 := h i j 22
  have x00_23 := h i j 23
  have x00_26 := h i j 26
  have x10_11 := h (i-1) j 11
  simp [Rule, gate] at *
  grind

private theorem c21 (i j : Int) : X i j 21 = false := by
  have a := c26 h w i j
  have b := c25 h w i j
  have c := h i j 21
  have d := h i j 23
  simp [Rule,gate] at c d
  grind

set_option maxHeartbeats 1600000 in
private theorem c16 (i j : Int) : X i j 16 = false := by
  have a := c20 h w i j
  have b := c21 h w i j
  have c := c10 h w i (j-1)
  have d := c15 h w i (j-1)
  have e := c21 h w i (j-1)
  have f := w (i-1) j
  have g := c10 h w (i-1) j
  have k := w (i-1) (j-1)
  have l := c10 h w (i-1) (j-1)
  have m := c10 h w (i-1-1) j
  have x00_16 := h i j 16
  have x00_18 := h i j 18
  have x00_19 := h i j 19
  have x00_22 := h i j 22
  have x01_6 := h i (j-1) 6
  have x01_8 := h i (j-1) 8
  have x01_10 := h i (j-1) 10
  have x01_11 := h i (j-1) 11
  have x01_12 := h i (j-1) 12
  have x01_13 := h i (j-1) 13
  have x01_16 := h i (j-1) 16
  have x01_19 := h i (j-1) 19
  have x01_22 := h i (j-1) 22
  have x10_5 := h (i-1) j 5
  have x10_7 := h (i-1) j 7
  have x10_8 := h (i-1) j 8
  have x10_9 := h (i-1) j 9
  have x10_12 := h (i-1) j 12
  have x11_5 := h (i-1) (j-1) 5
  have x11_6 := h (i-1) (j-1) 6
  have x11_7 := h (i-1) (j-1) 7
  have x11_8 := h (i-1) (j-1) 8
  have x12_2 := h (i-1) (j-1-1) 2
  have x20_4 := h (i-1-1) j 4
  have x20_7 := h (i-1-1) j 7
  have x20_9 := h (i-1-1) j 9
  have x21_3 := h (i-1-1) (j-1) 3
  have x21_4 := h (i-1-1) (j-1) 4
  simp [Rule, gate] at *
  grind (branches := 64)

private theorem c13 (i j : Int) : X i j 13 = true := by
  have a := c15 h w i j
  have b := c16 h w i j
  have r := h i j 13
  simp [Rule,gate,a,b] at r
  exact r

private theorem c11 (i j : Int) : X i j 11 = false := by
  have a := c13 h w i j
  have r := h i j 11
  simp [Rule,gate,a] at r
  exact r

private theorem c6 (i j : Int) : X i j 6 = false := by
  have a := c10 h w i j
  have b := c11 h w i j
  have c := w (i-1) j
  have d := c10 h w (i-1) j
  have e := c13 h w (i-1) j
  have f := c14 h w (i-1) j
  have g := w (i-1-1) j
  have k := c10 h w (i-1-1) j
  have l := c11 h w (i-1-1) j
  have x00_6 := h i j 6
  have x00_8 := h i j 8
  have x10_3 := h (i-1) j 3
  have x10_4 := h (i-1) j 4
  have x10_5 := h (i-1) j 5
  have x10_7 := h (i-1) j 7
  have x10_8 := h (i-1) j 8
  have x10_9 := h (i-1) j 9
  have x10_12 := h (i-1) j 12
  have x10_13 := h (i-1) j 13
  have x11_1 := h (i-1) (j-1) 1
  have x20_2 := h (i-1-1) j 2
  have x20_6 := h (i-1-1) j 6
  have x20_8 := h (i-1-1) j 8
  have x30_1 := h (i-1-1-1) j 1
  simp [Rule, gate] at *
  grind

private theorem c9 (i j : Int) : X i j 9 = false := by
  have a := c13 h w i j
  have b := c14 h w i j
  have c := w i (j-1)
  have d := c6 h w i (j-1)
  have e := c10 h w i (j-1)
  have f := c13 h w i (j-1)
  have k := c14 h w i (j-1)
  have l := c6 h w (i-1) j
  have m := c6 h w (i-1) (j-1)
  have x00_9 := h i j 9
  have x00_12 := h i j 12
  have x00_13 := h i j 13
  have x01_3 := h i (j-1) 3
  have x01_4 := h i (j-1) 4
  have x01_7 := h i (j-1) 7
  have x01_9 := h i (j-1) 9
  have x01_12 := h i (j-1) 12
  have x01_13 := h i (j-1) 13
  have x02_1 := h i (j-1-1) 1
  simp [Rule, gate] at *
  grind

theorem c4 (i j : Int) : X i j 4 = false := by
  have a := c9 h w i j
  have b := c10 h w i j
  have c := h i j 4
  have d := h i j 7
  simp [Rule,gate] at c d
  grind

theorem fixed (i j : Int) (lo : 4 ≤ t) (hi : t ≤ 15) :
    X i j t = ordinary 2 t := by
  have s4 := c4 h w i j
  have s5 := w i j
  have s6 := c6 h w i j
  have s9 := c9 h w i j
  have s10 := c10 h w i j
  have s11 := c11 h w i j
  have s13 := c13 h w i j
  have s14 := c14 h w i j
  have s15 := c15 h w i j
  have a := c4 h w (i-1) j
  have b := c4 h w i (j-1)
  have c := c6 h w (i-1) j
  have s7 := h i j 7
  have s8 := h i j 8
  have s12 := h i j 12
  simp [Rule,gate,s9,s10,s11,s14,s15,a,b,c] at s7 s8 s12
  have cases : t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 ∨
      t = 10 ∨ t = 11 ∨ t = 12 ∨ t = 13 ∨ t = 14 ∨ t = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [ordinary, *]

theorem first (i j : Int) :
    X i j 1 = X i (j-1) 1 ∧ X i j 2 = !X (i-1) j 1 ∧ X i j 3 = !X i j 1 := by
  have a := c4 h w i j
  have b := w i j
  have c := c6 h w i j
  have d := h i j 1
  have e := h i j 2
  have f := h i j 3
  simp [Rule,gate,a,b,c] at d e f
  rw [d,f,e]
  simp

theorem invariant (i j : Int) : X i j 1 = code X i := by
  have m (k : Int) := (first h w i k).1
  suffices aux : ∀ n : Nat, ∀ k : Int, k.natAbs ≤ n → X i k 1 = code X i from
    aux j.natAbs j (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro k e
    rw [show k = 0 by omega]
    rfl
  | succ n ih =>
    intro k e
    by_cases d : 0 < k
    · rw [m k,ih _ (by omega)]
    by_cases r : k = 0
    · rw [r]; rfl
    have q := m (k+1)
    rw [show k+1-1 = k by omega] at q
    exact q.symm.trans (ih _ (by omega))

end Three
end IMark.Long.Inverse.Quiet
