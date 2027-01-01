import IMark.Research.RayOneBlocks

/-!
# The last two states and their exact merging time

From a scale P=d^(i+1), i≥2, read the two blocks [P,2P), [2P,3P).
All starting states now have two possible images. In the third block,
skip its first subblock and continue in its second one. Repeating this
descent reaches the final ordinary d-block with exactly two images.
They disagree in the first output and agree in the next two.
-/

namespace IMark.Driven.OneModThree

variable {k i n : Nat}

private def keep (p : Level) (b : Bool) : Memory :=
  if b then (#v[1,8,8,6,1,8]).get p else (#v[9,2,2,4,9,2]).get p

/-- The two initial memories have entries at most one. -/
def seed (p : Level) (b : Bool) : Memory :=
  if b then (#v[0,0,0,0,5,1]).get p else (#v[0,0,0,1,0,0]).get p

private def two (p : Level) (x : Memory) := effect p 2 (effect p 1 x)

private theorem pair : ∀ p : Level, 3 ≤ p.val →
    (∀ x : Memory, ∃ b : Bool, two p x=keep p b) ∧
    (∀ b : Bool, two p (seed p b)=keep p b) := by decide +kernel

private theorem descend : ∀ p : Level, ∀ small b : Bool,
    effect p 11 (keep (levelUp small p) b)=keep p b := by decide +kernel

private theorem final_level (k : Nat) (hi : 2 ≤ i) : 3 ≤ (level k i).val := by
  have twoUp : ∀ p : Level, ∀ b : Bool, 3 ≤ (levelUp b (levelUp b p)).val := by decide +kernel
  rw [show i=i-2+1+1 by omega,level,level]
  exact twoUp _ _

/-- The d+d²+...+d^i heaps skipped during descent. -/
def gap (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => width k i + gap k i

def front (k i : Nat) := (width k i + width k i) + gap k i
def time (k i : Nat) := front k i + 3

private theorem first_pair (k i : Nat) (x : Memory) :
    steps (stream k) (width k i) (width k i+width k i) x = two (level k i) x := by
  have hd := large k
  have first : letter k 1 = 1 := by
    have e := at_digit (k := k) 0 (show 1 < d k by omega)
    rw [Nat.mul_zero,Nat.zero_add,zero] at e
    exact e
  have second : letter k 2 = 2 := by
    have e := at_digit (k := k) 0 (show 2 < d k by omega)
    rw [Nat.mul_zero,Nat.zero_add,zero] at e
    exact e
  have e := aligned_effect k i 1 (by decide) x
  rw [Nat.mul_one,first] at e
  rw [steps_add,e,← Nat.mul_two,aligned_effect _ _ _ (by decide),second]
  rfl

private theorem inner (i : Nat) (hn : 0 < n) (z : letter k n=3) (b : Bool) :
    steps (stream k) (width k i*n) (gap k i) (keep (level k i) b) = keep 0 b := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih =>
    have hd := large k
    have pos := Nat.mul_pos (by omega : 0 < d k) hn
    have a : letter k (d k*n)=11 := by
      have e := at_digit (k := k) n (show 0 < d k by omega)
      rw [z] at e
      exact e
    have c : letter k (d k*n+1)=3 := by rw [at_digit _ (by omega),z];rfl
    rw [gap,steps_add,wider,Nat.mul_assoc,aligned_effect _ _ _ pos,a,
      show level k (i+1)=levelUp (k==0) (level k i) from rfl,descend,
      ← Nat.mul_succ]
    exact ih (by omega) c

private theorem edge_position (i : Nat) (hn : 0 < n) (z : letter k n=3) :
    ∃ q, 0 < q ∧ letter k q=3 ∧ width k i*n+gap k i=d k*q := by
  induction i generalizing n with
  | zero => exact ⟨n,hn,z,by simp [gap,width]⟩
  | succ i ih =>
    have hd := large k
    have c : letter k (d k*n+1)=3 := by rw [at_digit _ (by omega),z];rfl
    obtain ⟨q,pos,e,t⟩ := ih (Nat.succ_pos _) c
    exact ⟨q,pos,e,by rw [gap,wider,Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_succ,t]⟩

private theorem three (k : Nat) : letter k 3=3 := by
  have h := at_digit (k := k) 0 (show 3 < d k from large k)
  rw [Nat.mul_zero,Nat.zero_add,zero] at h
  exact h

private theorem at_front {x : Memory} {b : Bool}
    (hit : two (level k i) x=keep (level k i) b) :
    steps (stream k) (width k i) (front k i) x = keep 0 b := by
  rw [front,steps_add,first_pair,hit,
    show width k i+(width k i+width k i)=width k i*3 by omega]
  exact inner _ (by decide) (three k) b

private theorem final_steps {x : Memory} {b : Bool}
    (hit : two (level k i) x=keep (level k i) b) :
    steps (stream k) (width k i) (front k i+2) x = (if b then 8 else 12) ∧
    steps (stream k) (width k i) (time k i) x=1 := by
  have hd := large k
  obtain ⟨q,pos,z,eq⟩ := edge_position i (by decide) (three k)
  have next : width k i+front k i=d k*q := by unfold front;omega
  rw [time,steps_add,steps_add (stream k) _ _ _ x,at_front hit,next]
  have e (j : Nat) (small : j < d k) : steps (stream k) (d k*q) (j+1) (keep 0 b) =
      Nat.repeat plain j (first 3 (keep 0 b)) := by
    induction j with
    | zero => rw [steps,Function.comp_apply,steps,Nat.add_zero,first_update k pos,z];rfl
    | succ j ih =>
      rw [steps,Function.comp_apply,ih (by omega),free_update _ _ (by omega) small]
      rfl
  rw [e 1 (by omega),e 2 (by omega)]
  cases b <;> decide +kernel

theorem complete (k : Nat) (hi : 2 ≤ i) (x : Memory) :
    steps (stream k) (width k i) (time k i) x=1 := by
  obtain ⟨b,h⟩ := (pair _ (final_level k hi)).1 x
  exact (final_steps h).2

theorem last (k : Nat) (hi : 2 ≤ i) (b : Bool) :
    steps (stream k) (width k i) (front k i+2) (seed (level k i) b) =
      (if b then 8 else 12) :=
  (final_steps ((pair _ (final_level k hi)).2 b)).1

end IMark.Driven.OneModThree
