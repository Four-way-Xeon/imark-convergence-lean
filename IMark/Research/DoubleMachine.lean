import Std

/-!
# Finite disagreement machines for the subtraction ratio 1 to 2

Each binary history is represented by the distance to its newest true
bit, truncated at two. If two histories have different distances, the
third possible distance (their "hole") tracks the disagreement.
-/

namespace IMark.Long.Double

def ageStep (x : Nat) (b : Bool) : Nat := if b then 0 else if x = 0 then 1 else 2
def hit (x : Nat) (blocked : Bool) : Bool := !blocked && x == 2
def hole (x y : Nat) := 3-(x+y)
def keep (l : Nat) (b : Bool) : Bool := !b || l != 0
def nextHole (l : Nat) (b : Bool) := if b then 0 else (l+1)%3

theorem hole_step (x y : Nat) (hx : x < 3) (hy : y < 3) (b : Bool)
    (hn : ageStep x (hit x b) ≠ ageStep y (hit y b)) :
    x ≠ y ∧ keep (hole x y) b = true ∧
    hole (ageStep x (hit x b)) (ageStep y (hit y b)) = nextHole (hole x y) b := by
  have check : ∀ x y : Fin 3, ∀ b : Bool,
      ageStep x.val (hit x.val b) ≠ ageStep y.val (hit y.val b) →
      x.val ≠ y.val ∧ keep (hole x.val y.val) b = true ∧
      hole (ageStep x.val (hit x.val b)) (ageStep y.val (hit y.val b)) =
        nextHole (hole x.val y.val) b := by decide +kernel
  exact check ⟨x, hx⟩ ⟨y, hy⟩ b hn

def refresh (d t a : Nat) (b : Bool) : Nat := if d ∣ t then ageStep a b else a
def slot (d t : Nat) (b : Bool) := decide (d ∣ t) && b

abbrev State0 := Nat × Nat × Nat × Nat
abbrev State1 := Nat × Nat × Nat × Nat × Nat × Nat

def choices0 (t : Nat) (s : State0) : List State0 :=
  let (l,x,y,z) := s
  [false,true].flatMap fun d₄ =>
  [false,true].flatMap fun d₆ =>
  [false,true].flatMap fun d₉ =>
    let b₆ := slot 6 t (hit z (slot 12 t d₆ || slot 18 t d₆))
    let b₂ := slot 2 t (hit x (slot 4 t d₄ || b₆))
    let b₃ := slot 3 t (hit y (b₆ || slot 9 t d₉))
    let b := b₂ || b₃
    if keep l b then
      [(nextHole l b, refresh 2 t x b₂, refresh 3 t y b₃, refresh 6 t z b₆)]
    else []

def symbol (x y : Nat) (block₀ block₁ : Bool) : Nat :=
  if hit x block₀ then 0 else if hit y block₁ then 1 else 2

def signal (d t x y : Nat) (b₀ b₁ : Bool) : Nat :=
  if d ∣ t then
    let avail := decide (2*d ∣ t ∨ 3*d ∣ t)
    symbol x y (avail && b₀) (avail && b₁)
  else 2

def signals (d t x y : Nat) : List Nat :=
  if d ∣ t then
    if 2*d ∣ t ∨ 3*d ∣ t then
      (if x = 2 then [0] else []) ++ (if y = 2 then [1] else []) ++ [2]
    else [symbol x y false false]
  else [2]

theorem signal_mem (d t x y : Nat) (b₀ b₁ : Bool) :
    signal d t x y b₀ b₁ ∈ signals d t x y := by
  by_cases ha : d ∣ t
  · by_cases hb : 2*d ∣ t ∨ 3*d ∣ t
    · by_cases hx : x = 2 <;> by_cases hy : y = 2 <;> cases b₀ <;> cases b₁ <;>
        simp [signal, signals, ha, hb, hx, hy, symbol, hit]
    simp [signal, signals, ha, hb]
  simp [signal, signals, ha]

def choices1 (t : Nat) (s : State1) : List State1 :=
  let (l,z,x₀,x₁,y₀,y₁) := s
  (signals 2 t x₀ x₁).flatMap fun x =>
  (signals 3 t y₀ y₁).flatMap fun y =>
    let zero := hit z (x == 0 || y == 0)
    let b := zero || x == 1 || y == 1
    if keep l b then
      [(nextHole l b, ageStep z zero, refresh 2 t x₀ (x == 0),
        refresh 2 t x₁ (x == 1), refresh 3 t y₀ (y == 0), refresh 3 t y₁ (y == 1))]
    else []

def all0 : List State0 :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
  (List.range 3).flatMap fun c => (List.range 3).map fun d => (a,b,c,d)

def all1 : List State1 :=
  (List.range 3).flatMap fun a => (List.range 3).flatMap fun b =>
  (List.range 3).flatMap fun c => (List.range 3).flatMap fun d =>
  (List.range 3).flatMap fun e => (List.range 3).map fun f => (a,b,c,d,e,f)

def reachable {α : Type} [BEq α] (step : Nat → α → List α) (initial : List α) :
    Nat → List α
  | 0 => initial
  | t+1 => ((reachable step initial t).flatMap (step t)).eraseDups

theorem empty0 : reachable choices0 all0 40 = [] := by decide +kernel

theorem empty1 : reachable choices1 all1 77 = [] := by decide +kernel

end IMark.Long.Double
