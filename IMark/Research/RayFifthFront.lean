import IMark.Research.RayFifthPath

/-!
# Exact reset in the two single-divisor variants of the step-five pairs

For P=d^(i+1), the front consists of j blocks of width P and another
j subblocks of each width P/d, ..., d. Its next site is the last
possible disagreement, witnessed by the seed pair from RayFifthPath.
-/

namespace IMark.Driven.Fifth

variable {t : Kind} {k i n : Nat}

def gap (t : Kind) (k : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => width t k i+gap t k i

def front (t : Kind) (k i : Nat) := width t k i*jump t+gap t k i*jump t
def time (t : Kind) (k i : Nat) := front t k i+v t+1
def origin (t : Kind) (k i : Nat) := width t k i*u t

private theorem root_at (t : Kind) (k : Nat) {j : Nat} (small : j < 6) :
    letter t k j=child t 0 j := by
  have hd := large t k
  have e := at_digit (k := k) (t := t) 0 (show j < d t k by omega)
  rw [Nat.mul_zero,Nat.zero_add,zero] at e
  exact e

private theorem first (t : Kind) (k i : Nat) (x : Raw t) :
    steps (stream t k) (origin t k i) (width t k i*jump t) x =
      decode t (entry t (level i) (encode t x)) := by
  have ⟨a,b,c,e⟩ := root t
  have casesU : u t=1 ∨ u t=2 := by unfold u;split <;> omega
  rcases casesU with one|two
  · rw [origin,one,show jump t=1 by unfold jump;omega,Nat.mul_one (width t k i)]
    have h := aligned_effect t k i 1 (by decide) x
    rw [Nat.mul_one,root_at t k (by decide),a] at h
    rw [entry,ite_eq_left one]
    simpa only [Nat.mul_one] using h
  rw [origin,two,show jump t=3 by unfold jump;omega,entry,ite_eq_right (by omega)]
  have eq : width t k i*3=width t k i+(width t k i+width t k i) := by omega
  rw [eq,steps_add,steps_add,← Nat.mul_succ,← Nat.mul_succ,
    aligned_effect t k i 2 (by decide),aligned_effect t k i 3 (by decide),inverse,
    aligned_effect t k i 4 (by decide),inverse,root_at _ _ (by decide : 2 < 6),
    root_at _ _ (by decide : 3 < 6),root_at _ _ (by decide : 4 < 6),b,c,e]

private theorem subblocks (hn : 0 < n) (q : Code) (j : Nat) (hj : j ≤ d t k) :
    steps (stream t k) (width t k (i+1)*n) (width t k i*j) (decode t q)=
      decode t (compose t (level i) (letter t k n) q j) := by
  induction j with
  | zero => rw [Nat.mul_zero];rfl
  | succ j ih =>
    have hd := large t k
    have pos := Nat.mul_pos (by omega : 0 < d t k) hn
    have e : width t k (i+1)*n+width t k i*j=width t k i*(d t k*n+j) := by
      rw [wider,Nat.mul_assoc,Nat.mul_add]
    rw [Nat.mul_succ,steps_add,ih (by omega),e,aligned_effect _ _ _ _ (by omega),
      inverse,at_digit n (by omega),compose]

private theorem inner (i : Nat) (hn : 0 < n) (label : letter t k n=active t)
    {b : Bool} {q : Code} (yes : kept t (level i) b q=true) :
    ∃ m r, 0 < m ∧ letter t k m=active t ∧
      width t k i*n+gap t k i*jump t=d t k*m ∧
      steps (stream t k) (width t k i*n) (gap t k i*jump t) (decode t q)=decode t r ∧
      kept t 0 b r=true := by
  induction i generalizing n q with
  | zero =>
    refine ⟨n,q,hn,label,by simp [width,gap],?_,yes⟩
    rw [gap,Nat.zero_mul];rfl
  | succ i ih =>
    have hd := large t k
    obtain ⟨jumpPos,jumpLt,_,again,_⟩ := digits t
    have low : jump t < d t k := by omega
    have childLabel : letter t k (d t k*n+jump t)=active t := by
      rw [at_digit _ low,label,again]
    obtain ⟨m,r,pos,same,eq,moves,endState⟩ := ih (by omega) childLabel (down t _ b q yes)
    have e : width t k (i+1)*n+width t k i*jump t=width t k i*(d t k*n+jump t) := by
      rw [wider,Nat.mul_assoc,Nat.mul_add]
    refine ⟨m,r,pos,same,?_,?_,endState⟩
    · rw [gap,Nat.add_mul,← Nat.add_assoc,e,eq]
    rw [gap,Nat.add_mul,steps_add,subblocks hn q _ (by omega),label,e]
    exact moves

private theorem tail {x : Raw t} {b : Bool}
    (yes : kept t (level i) b (entry t (level i) (encode t x))=true) :
    (game t k).atDigit (steps (stream t k) (origin t k i) (front t k i+v t) x) 0 =
      (if b then 3 else 2) ∧
    steps (stream t k) (origin t k i) (time t k i) x=common t := by
  have hd := large t k
  have bound := bounds t
  have ⟨jpos,_,lt,_,out0⟩ := digits t
  have rootLetter : letter t k (mark t)=active t := root_at _ _ lt
  obtain ⟨m,r,pos,lab,eq,move,good⟩ := inner i (by unfold mark;omega) rootLetter yes
  have e : origin t k i + width t k i*jump t=width t k i*mark t := by
    rw [origin,mark,Nat.mul_add]
  have next : origin t k i+front t k i=d t k*m := by
    rw [front,← Nat.add_assoc,e,eq]
  have go : steps (stream t k) (origin t k i) (front t k i) x=decode t r := by
    rw [front,steps_add,first,e,move]
  have finalBlock : steps (stream t k) (origin t k i) (front t k i+v t) x=terminal t r := by
    have a := initial (t := t) (k := k) (i := v t-1) pos (decode t r) (by omega)
    rw [Nat.sub_add_cancel (by omega),lab,out0] at a
    rw [steps_add,go,next]
    exact a
  have last := ends t b r good
  refine ⟨?_,?_⟩
  · exact (congrArg (fun y : Raw t => (game t k).atDigit y 0) finalBlock).trans last.1
  rw [time,steps,Function.comp_apply,finalBlock,← Nat.add_assoc,next,
    free_step m (by omega) (by omega)]
  exact last.2

theorem complete (t : Kind) (k : Nat) (hi : 2 ≤ i) (x : Raw t) :
    steps (stream t k) (origin t k i) (time t k i) x=common t := by
  obtain ⟨b,e⟩ := enters t (level i) (high hi) (encode t x)
  exact (tail (k := k) e).2

theorem last (t : Kind) (k : Nat) (hi : 2 ≤ i) (b : Bool) :
    (game t k).atDigit (steps (stream t k) (origin t k i) (front t k i+v t)
      (seed t (level i) b)) 0 = (if b then 3 else 2) :=
  (tail (k := k) (seeds t _ (high hi) b).1).1

end IMark.Driven.Fifth
