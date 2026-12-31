import IMark.Research.FloorPairClause
import IMark.Research.FloorSeparation

/-!
# Allowing a guessed trajectory on the top row

A predicted game reads its own recent subtraction values and the true
quotients. The top row can therefore be replaced by any trajectory
following the game, even from an unrestricted initial history.
-/

namespace IMark.Long.Floor

open Density

def flag (p : Nat → Nat) (n : Nat) := if p n = 0 then 1 else 0

def zeros (p : Nat → Nat) (a n : Nat) := total (flag p) a n

theorem flag_iff {p : Nat → Nat} {n : Nat} : flag p n = 1 ↔ p n = 0 := by
  simp [flag]

def readRow (u v : Nat) (p : Nat → Nat) (d : Nat) := if d = 1 then p else value u v

def Diagram.scan (g : Diagram) (p : Nat → Nat) (n i : Nat) : Bool :=
  decide (readRow g.u g.v p (g.denominator i) (n/g.denominator i-g.distance i) = 0)

def Diagram.rating (g : Diagram) (p : Nat → Nat) (n : Nat) := g.table (pack (g.scan p n) 10)

def Lookup.scan (l : Lookup) (g : Diagram) (p : Nat → Nat) (n i : Nat) : Bool :=
  decide (readRow g.u g.v p (l.den i) (n/l.den i-l.dist i) = 0)

def Lookup.rating (l : Lookup) (g : Diagram) (p : Nat → Nat) (n : Nat) :=
  l.table (pack (l.scan g p n) l.width)

def Agree (v : Nat) (p f : Nat → Nat) (n : Nat) : Prop :=
  ∀ k, k < v → (f (n-1-k) = 0 ↔ p (n-1-k) = 0)

def Sends (v : Nat) (p w h f : Nat → Nat) (n : Nat) : Prop :=
  432+w n ≤ 20*zeros p n 72+w (n+72) ∧
  (432+w n = 20*zeros p n 72+w (n+72) →
    Encodes v h f (n+72) ∧ ¬ Agree v p f (n+72))

theorem Diagram.rating_real (g : Diagram) : g.rating (value g.u g.v) = g.score := by
  funext n
  have he : g.scan (value g.u g.v) n = g.digit n := by
    funext i
    simp [scan,readRow,digit]
  rw [rating,score,he]

theorem Lookup.rating_real (l : Lookup) (g : Diagram) :
    l.rating g (value g.u g.v) = l.read g := by
  funext n
  have he : l.scan g (value g.u g.v) n = l.digit g n := by
    funext i
    simp [scan,readRow,digit]
  rw [rating,read,he]

end IMark.Long.Floor
