import IMark.Research.FifthStairScan

/-!
# Pieces of the first digit row that do not depend on k

Starting at offset eight needs an exception at the lowest scale.
We only use that piece after increasing the scale at least once.
-/

namespace IMark.Driven.Fifth.Stair

variable {t : Kind} {a k q r i : Nat} {s : Letter} {p : Level} {x : Code}

def suffixRow (t : Kind) (k : Nat) (p : Level) (s : Letter) (a : Nat) (x : Code) :=
  cut t p s a x (d t k-a)

def Stable (t : Kind) (p : Level) (s : Letter) (a : Nat) (x : Code) :=
  small t=false → cut t p s a x (16-a)=cut t p s a x (11-a)

instance (t : Kind) (p : Level) (s : Letter) (a : Nat) (x : Code) :
    Decidable (Stable t p s a x) := by unfold Stable;infer_instance

private theorem same (t : Kind) (s : Letter) (k i : Nat) :
    child t s (11+5*k+i)=child t s (11+i) := by
  have e : slot (11+5*k+i)=slot (11+i) := by
    unfold slot;split <;> split <;> omega
  unfold child
  rw [e]

private theorem same_five (t : Kind) (s : Letter) (p : Level) (k : Nat) (x : Code) :
    cut t p s (11+5*k) x 5 = cut t p s 11 x 5 := by
  simp only [cut,same]

theorem suffix_ok (k : Nat) (ha : a≤11) (ok : Stable t p s a x) :
    suffixRow t k p s a x=suffixRow t 0 p s a x := by
  cases sm : small t with
  | true => simp [suffixRow,d,sm]
  | false =>
    simp only [suffixRow,d,sm,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.add_zero]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show 11+5*(k+1)-a=11+5*k-a+5 by omega,cut_add,ih,
        show a+(11+5*k-a)=11+5*k by omega,same_five]
      have z := ok sm
      rw [show 16-a=11-a+5 by omega,cut_add,Nat.add_sub_of_le ha] at z
      exact z

theorem at_small (t : Kind) (k : Nat) (h : i<d t k) :
    letter t k i=child t 0 i := by
  simpa only [Nat.mul_zero,Nat.zero_add,zero] using at_digit (t:=t) (k:=k) 0 h

theorem in_zero (p : Level) (x : Code) (h : a+i≤d t k) :
    scan t k p a x i=cut t p 0 a x i := by
  simpa only [Nat.mul_zero,Nat.zero_add,zero] using in_row (k:=k) (t:=t) (a:=a) (i:=i) 0 p x h

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

theorem start_stable : ∀ t : Kind, ∀ x : Code, Stable t 0 0 1 x := by decide +kernel

private theorem first_stable : ∀ p : Level, ∀ x : Code, Stable 1 p 0 6 x := by decide +kernel
private theorem last_stable : ∀ p : Level, 0<p.val → ∀ x : Code, Stable 3 p 0 8 x :=
  by decide +kernel

theorem six_tail (k : Nat) (p : Level) (x : Code) :
    inside 1 k p 5 (d 1 k*2+1) x=
      effect 1 p (child 1 2 0) (effect 1 (up p) 1 (suffixRow 1 0 p 0 6 x)) := by
  have hd := large 1 k
  have e : d 1 k*2+1-(5+1)=(d 1 k-6)+d 1 k+1 := by omega
  have one : letter 1 k 1=1 := (at_small _ _ (by omega)).trans rfl
  have two : letter 1 k 2=2 := (at_small _ _ (by omega)).trans rfl
  rw [inside,e,scan,scan_add,in_zero p x (by omega),
    show 5+1+(d 1 k-6)=d 1 k*1 by omega,show 5+1+(d 1 k-6+d 1 k)=d 1 k*2+0 by omega,
    at_digit 2 (by omega),row,one,two]
  exact congrArg (fun y => effect 1 p (child 1 2 0) (effect 1 (up p) 1 y))
    (suffix_ok k (by decide) (first_stable p x))

theorem eight_tail (k : Nat) (p : Level) (x : Code) (hp : 0<p.val) :
    inside 3 k p 7 (d 3 k*1+3) x=compose 3 p 1 (suffixRow 3 0 p 0 8 x) 3 := by
  have hd : 11≤d 3 k := Nat.le_add_right 11 (5*k)
  have one : letter 3 k 1=1 := (at_small _ _ (by omega)).trans rfl
  rw [inside,show d 3 k*1+3-(7+1)=d 3 k-8+3 by omega,scan_add,
    in_zero p x (by omega),show 7+1+(d 3 k-8)=d 3 k*1 by omega,
    rowPrefix 1 p _ (by omega),one]
  exact congrArg (fun y => compose 3 p 1 y 3)
    (suffix_ok k (by decide) (last_stable p hp x))

end IMark.Driven.Fifth.Stair
