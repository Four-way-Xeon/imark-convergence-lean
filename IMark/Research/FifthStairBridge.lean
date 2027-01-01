import IMark.Research.FifthStairBase

/-!
# Fixed transformations on the open intervals

All four initial intervals are sent to one of two transformations.
In the first game they coincide. Each transformation is fixed by
the recursive decomposition, including the level change in its middle.
-/

namespace IMark.Driven.Fifth.Stair

def tip (t : Kind) (b : Bool) : Letter :=
  if u t=1 then 2 else if b then 3 else if small t then 5 else 1

def lead (t : Kind) (i : Edge) := letter t 0 (left t i)
def last (t : Kind) (i : Edge) := letter t 0 (right t 0 i)

def growMap (t : Kind) (p : Level) (s r : Letter) (f : Code → Code) (x : Code) :=
  compose t p r (f (suffixRow t 0 p s (jump t+1) x)) (jump t)

def baseMap (t : Kind) (i : Edge) (p : Level) (x : Code) :=
  growMap t p (lead t i) (last t i)
    (inside t 0 (up p) (left t i) (right t 0 i)) x

/-- Two ordinary blocks in the first game, one in the second,
followed by one amplification. No numerical lookup list is needed. -/
def bridge (t : Kind) (b : Bool) (p : Level) (x : Code) :=
  let mid := if u t=1 then fun y => effect t (up p) (child t 0 4)
        (effect t (up p) (child t 0 3) y)
    else effect t (up p) (child t 0 (if b then 4 else 2))
  let l := if u t=1 then 2 else if b then 3 else 1
  let r := if u t=1 then 5 else if b then 5 else 3
  growMap t p (child t 0 l) (child t 0 r) mid x

set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

theorem lead_jump : ∀ t : Kind, ∀ i : Edge,
    child t (lead t i) (jump t)=tip t (oddEdge i) ∧
    child t (last t i) (jump t)=tip t (!oddEdge i) := by decide +kernel

theorem tip_jump : ∀ t : Kind, ∀ b : Bool, child t (tip t b) (jump t)=tip t b :=
  by decide +kernel

theorem lead_ok : ∀ t : Kind, ∀ i : Edge, ∀ p : Level, ∀ x : Code,
    Stable t p (lead t i) (jump t+1) x := by decide +kernel

theorem tip_ok : ∀ t : Kind, ∀ b : Bool, ∀ p : Level, ∀ x : Code,
    Stable t p (tip t b) (jump t+1) x := by decide +kernel

theorem base_eq : ∀ t : Kind, ∀ i : Edge, ∀ p : Level, ∀ x : Code,
    baseMap t i p x=bridge t (oddEdge i) p x := by decide +kernel

theorem bridge_eq : ∀ t : Kind, ∀ b : Bool, ∀ p : Level, ∀ x : Code,
    growMap t p (tip t b) (tip t (!b)) (bridge t b (up p)) x=
      bridge t b p x := by decide +kernel

end IMark.Driven.Fifth.Stair
