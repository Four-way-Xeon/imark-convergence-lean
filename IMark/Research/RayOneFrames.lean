import IMark.Research.RayOneValues

/-!
# Six tables suffice at all heights and for all d=4+3k

There are 16 entering pairs, each packed in base four. One nibble
gives the output pair. Each row is ordered by the twelve letters.
The first table is for d sites. At d² sites the two cases d=4 and
d≥7 may differ. At d³ sites the tables meet, then cycle with period
three. A row of digits contains four children and k copies of a
three-child word. Checking lengths 4, 7 and 10 certifies every k.
-/

namespace IMark.Driven.OneModThree

abbrev Memory := Fin 16
abbrev Level := Fin 6

private def book : Vector (Vector Nat 12) 6 := #v[
  #v[0x9961996166629961,0x8842884288426662,0x8841884188429961,0x9961996166629961,
     0x9961996166629961,0x8842884288426662,0x8841884188429961,0x8842884288426662,
     0x9961996166629961,0x8841884188429961,0x8841884188429961,0x8841884188429961],
  #v[0x9961996166619961,0x4448444844489968,0x8842884288422222,0x8881888188821111,
     0x8881888188821111,0x9961996166619961,0x8848884888486668,0x4448444844489968,
     0x8842884288422222,0x9991999199929991,0x9961996166619961,0x8842884288422222],
  #v[0x9961996166619961,0x4444444444449964,0x8842884288422222,0x8881888188821111,
     0x8881888188821111,0x9961996166619961,0x8848884888486668,0x4444444444449964,
     0x8842884288422222,0x9991999199929991,0x9961996166619961,0x8842884288422222],
  #v[0x1111111111111111,0x9991999199919991,0x4444444444449964,0x8848884888488888,
     0x8848884888486668,0x8881888188821111,0x9961996166619961,0x9991999199929991,
     0x4444444444449964,0x8842884288422222,0x8881888188821111,0x4444444444449964],
  #v[0x8888888888888888,0x8882888288822222,0x9991999199929991,0x6666666666669966,
     0x9961996166619961,0x8848884888486668,0x8881888188821111,0x8842884288422222,
     0x9991999199929991,0x4444444444449964,0x8848884888486668,0x9991999199929991],
  #v[0x6666666666666666,0x4444444444446664,0x8842884288422222,0x1111111111121111,
     0x8881888188821111,0x9961996166619961,0x8848884888486668,0x4444444444449964,
     0x8842884288422222,0x9991999199929991,0x9961996166619961,0x8842884288422222]]

def effect (p : Level) (s : Letter) (x : Memory) : Memory :=
  ⟨(((book.get p).get s) >>> (4*x.val))%16,Nat.mod_lt _ (by decide)⟩

def levelUp (small : Bool) (p : Level) : Level :=
  (#v[if small then 1 else 2,3,3,4,5,3]).get p

def level (k : Nat) : Nat → Level
  | 0 => 0
  | i+1 => levelUp (k==0) (level k i)

def first (s : Letter) : Endo 16 := (game 0).tick [out s]
def plain : Endo 16 := (game 0).tick []

private theorem low : ∀ s : Letter, ∀ x : Memory,
    plain (plain (plain (first s x)))=effect 0 s x ∧
    plain (plain (plain (effect 0 s x)))=effect 0 s x := by decide +kernel

theorem basic (k : Nat) (s : Letter) (x : Memory) :
    Nat.repeat plain (d k-1) (first s x)=effect 0 s x := by
  induction k with
  | zero => exact (low s x).1
  | succ k ih =>
    rw [show d (k+1)-1=d k-1+3 by unfold d;omega]
    change plain (plain (plain (Nat.repeat plain (d k-1) (first s x))))=_
    rw [ih]
    exact (low s x).2

def compose (p : Level) (s : Letter) (x : Memory) : Nat → Memory
  | 0 => x
  | i+1 => effect p (child s i) (compose p s x i)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 6000000 in
private theorem closed : ∀ p : Level, ∀ s : Letter, ∀ x : Memory,
    compose p s x 4=effect (levelUp true p) s x ∧
    compose p s x 7=effect (levelUp false p) s x ∧
    compose p s x 10=compose p s x 7 := by decide +kernel

private theorem long (p : Level) (s : Letter) (x : Memory) (k : Nat) :
    compose p s x (7+3*k)=compose p s x 7 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have same (i : Nat) : child s (7+3*k+i)=child s (7+i) := by
      have e : slot (7+3*k+i) = slot (7+i) := by
        apply Fin.ext
        change (if 7+3*k+i<4 then 7+3*k+i else 4+(7+3*k+i-4)%3)=
          (if 7+i<4 then 7+i else 4+(7+i-4)%3)
        split <;> split <;> omega
      unfold child
      rw [e]
    rw [Nat.mul_succ,← Nat.add_assoc,compose,compose,compose,ih,same 2,same 1,
      show child s (7+3*k)=child s 7 from same 0]
    exact (closed p s x).2.2

theorem lift (k i : Nat) (s : Letter) (x : Memory) :
    compose (level k i) s x (d k)=effect (level k (i+1)) s x := by
  cases k with
  | zero => exact (closed _ _ _).1
  | succ k =>
    rw [show d (k+1)=7+3*k by unfold d;omega,long]
    exact (closed _ _ _).2.1

end IMark.Driven.OneModThree
