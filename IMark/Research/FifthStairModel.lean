import IMark.Research.WaitBasic
import IMark.Research.RayFifthPairs

/-!
# The exact staircase, with all endpoints included

F(a) counts updates using the paper convention. The constant on a
plateau is a+F(a), the absolute heap where permanent agreement starts.
The two variants have different marker schedules.
-/

namespace IMark.Driven.Fifth.Stair

/-- At level h, the marker is a multiple of d obtained by appending
a digit j exactly h+1 times to c and then a single zero. When c≥d,
the definition uses the full base-d expansion of c. -/
def index (d j c : Nat) : Nat → Nat
  | 0 => d*c+j
  | h+1 => d*index d j c h+j

def stone (d j c h : Nat) := d*index d j c h

theorem stone_zero (d j c : Nat) : stone d j c 0=d*(d*c+j) := rfl

theorem stone_succ (d j c h : Nat) :
    stone d j c (h+1)=d*(stone d j c h+j) := rfl

def Span14 (d x y : Nat) (F : Nat → Nat) :=
  (∀ a, x<a+6*d+6 → a+5*d+4≤x → a+F a=y-2) ∧
    ∀ a, x<a+5*d+4 → a+6*d+6≤y → a+F a=y+1

def Formula14 (d : Nat) (F : Nat → Nat) :=
  (∀ a, a+6*d+6≤stone d 1 2 0 → a+F a=stone d 1 2 0+1) ∧
    ∀ h, Span14 d (stone d 1 2 h) (stone d 1 5 h) F ∧
      Span14 d (stone d 1 5 h) (stone d 1 2 (h+1)) F

def Span23 (d e f x y z : Nat) (F : Nat → Nat) :=
  ∀ a, x<a+e*d+3 → a+f*d+3≤y → a+F a=z+1

def Formula23 (d : Nat) (F : Nat → Nat) :=
  (∀ a, a+8*d+3≤stone d 3 1 0 → a+F a=stone d 3 3 0+1) ∧
    ∀ h, Span23 d 8 11 (stone d 3 1 h) (stone d 3 3 h) (stone d 3 5 h) F ∧
      Span23 d 11 8 (stone d 3 3 h) (stone d 3 5 h) (stone d 3 7 h) F ∧
      Span23 d 8 11 (stone d 3 5 h) (stone d 3 7 h) (stone d 3 1 (h+1)) F ∧
      Span23 d 11 8 (stone d 3 7 h) (stone d 3 1 (h+1)) (stone d 3 3 (h+1)) F

end IMark.Driven.Fifth.Stair
