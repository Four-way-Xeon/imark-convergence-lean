import IMark.Research.RayFifthMemory

/-!
# Eight tables for all scales

At each scale a complete block is a concatenation of its d child
blocks. For d≥11 the children after position 10 repeat in fives.
The products of lengths 11 and 16 agree, certifying all lengths
11+5k. From the fourth height onward the level repeats every five
steps, for both pairs and all their allowed divisors.
-/

namespace IMark.Driven.Fifth

def up (p : Level) : Level := (#v[1,2,3,4,5,6,7,3]).get p

def level : Nat → Level
  | 0 => 0
  | i+1 => up (level i)

def compose (t : Kind) (p : Level) (s : Letter) (x : Code) : Nat → Code
  | 0 => x
  | i+1 => effect t p (child t s i) (compose t p s x i)

private def Closed (t : Kind) (p : Level) (s : Letter) (x : Code) :=
    compose t p s x (d t 0) = effect t (up p) s x ∧
    (small t=false → compose t p s x 16 = compose t p s x 11)

private instance (t : Kind) (p : Level) (s : Letter) (x : Code) :
    Decidable (Closed t p s x) := by unfold Closed;infer_instance

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

private theorem case0 : ∀ p s x, Closed 0 p s x := by decide +kernel
private theorem case1 : ∀ p s x, Closed 1 p s x := by decide +kernel
private theorem case2 : ∀ p s x, Closed 2 p s x := by decide +kernel
private theorem case3 : ∀ p s x, Closed 3 p s x := by decide +kernel

private theorem closed (t : Kind) (p : Level) (s : Letter) (x : Code) :
    Closed t p s x := by
  have opts : t=0 ∨ t=1 ∨ t=2 ∨ t=3 :=
    (by decide : ∀ j : Kind, j=0 ∨ j=1 ∨ j=2 ∨ j=3) t
  rcases opts with rfl|rfl|rfl|rfl
  · exact case0 _ _ _
  · exact case1 _ _ _
  · exact case2 _ _ _
  exact case3 _ _ _

private theorem more (t : Kind) (p : Level) (s : Letter) (x : Code)
    (large : small t=false) (k : Nat) :
    compose t p s x (11+5*k)=compose t p s x 11 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have same (i : Nat) : child t s (11+5*k+i)=child t s (11+i) := by
      have e : slot (11+5*k+i)=slot (11+i) := by
        unfold slot;split <;> split <;> omega
      unfold child
      rw [e]
    rw [Nat.mul_succ,← Nat.add_assoc,compose,compose,compose,compose,compose,ih,
      same 4,same 3,same 2,same 1,show child t s (11+5*k)=child t s 11 from same 0]
    exact (closed t p s x).2 large

theorem lift (t : Kind) (k i : Nat) (s : Letter) (x : Code) :
    compose t (level i) s x (d t k)=effect t (level (i+1)) s x := by
  have eq : compose t (level i) s x (d t k)=compose t (level i) s x (d t 0) := by
    cases h : small t with
    | true => simp [d,h]
    | false => simp only [d,h,Bool.false_eq_true,↓reduceIte];exact more _ _ _ _ h k
  exact eq.trans (closed t (level i) s x).1

end IMark.Driven.Fifth
