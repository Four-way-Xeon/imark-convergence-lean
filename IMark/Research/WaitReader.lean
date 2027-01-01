import IMark.Research.RayPointwiseGame

/-!
# The least legal waiting time and simultaneous digit readers

Digits are read from most to least significant. All leading zeroes
are allowed, including the empty word for the pair (0,0).
-/

namespace IMark.Driven

namespace Rules

variable (R : Rules)

def Waits (a c : Nat) : Prop :=
  R.w ≤ c ∧ ∀ f g, R.Legal a f → R.Legal a g →
    ∀ m, a+c ≤ m → m < a+c+R.w → f m = g m

def LeastWait (a c : Nat) : Prop :=
  R.Waits a c ∧ ∀ d, R.Waits a d → c ≤ d

def ExactWait (F : Nat → Nat) : Prop := ∀ a, R.LeastWait a (F a)

end Rules

namespace Joint

abbrev Letter (b : Nat) := Fin b × Fin b

variable {b : Nat} {Q : Type}

def number (b : Nat) (a : Nat) (ds : List (Fin b)) : Nat :=
  ds.foldl (fun n d => b*n+d.val) a

def fst (w : List (Letter b)) := number b 0 (w.map Prod.fst)
def snd (w : List (Letter b)) := number b 0 (w.map Prod.snd)

structure Reader (b : Nat) (Q : Type) where
  initial : Q
  step : Q → Letter b → Q
  accept : Q → Bool
  states : List Q
  complete : ∀ q, q ∈ states

def Reader.run (A : Reader b Q) (q : Q) (w : List (Letter b)) := w.foldl A.step q

def Reader.Reads (A : Reader b Q) (P : Nat → Nat → Prop) :=
  ∀ w, A.accept (A.run A.initial w)=true ↔ P (fst w) (snd w)

def Regular (b : Nat) (P : Nat → Nat → Prop) :=
  ∃ (Q : Type) (_ : DecidableEq Q) (A : Reader b Q), A.Reads P

def Synchronized (b : Nat) (F : Nat → Nat) :=
  Regular b (fun a c => F a = c)

def Upper (F : Nat → Nat) (p q B : Nat) : Prop :=
  0<q ∧ (∀ a, q*F a≤p*a+B) ∧ ∀ A, ∃ a, A≤a ∧ p*a≤q*F a+B

def Lower (F : Nat → Nat) (p q B : Nat) : Prop :=
  0<q ∧ (∀ a, p*a≤q*F a+B) ∧ ∀ A, ∃ a, A≤a ∧ q*F a≤p*a+B

end Joint

end IMark.Driven
