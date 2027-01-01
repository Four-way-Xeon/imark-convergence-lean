import IMark.Research.FifthStairTail

/-!
# The first intervals before appending the repeated digit

For the first game the two intervals are listed twice to share the
same four-index induction as in the second game. At the base only
positive scales are needed.
-/

namespace IMark.Driven.Fifth.Stair

abbrev Edge := Fin 4

def oddEdge (i : Edge) := decide (i.val%2=1)

def left (t : Kind) (i : Edge) :=
  if u t=1 then (if oddEdge i then 5 else 2) else 1+2*i.val

def right (t : Kind) (k : Nat) (i : Edge) :=
  if u t=1 then (if oddEdge i then d t k*2+1 else 5)
  else if i=3 then d t k*1+3 else 3+2*i.val

/-- When the divisor is six we need only the copy k=0. -/
def Chosen (t : Kind) (k : Nat) := small t=true → k=0

theorem edges_lt (t : Kind) (k : Nat) (i : Edge) : left t i<right t k i := by
  have hd := large t k
  unfold left right
  split
  · split <;> omega
  split <;> omega

theorem left_same {t : Kind} {k : Nat} (hk : Chosen t k) (i : Edge) :
    letter t k (left t i)=letter t 0 (left t i) := by
  by_cases h : small t=true
  · rw [hk h]
  have hd : 11≤d t k ∧ 11≤d t 0 := by simp [d,h]
  have z : left t i≤7 := (by decide +kernel : ∀ s j, left s j≤7) t i
  rw [at_small _ _ (by omega),at_small t 0 (by omega)]

private theorem right_same_aux {t : Kind} {k a j : Nat}
    (ha : a<6) (hj : j<6) :
    letter t k (d t k*a+j)=letter t 0 (d t 0*a+j) := by
  have hd := large t k
  have he := large t 0
  rw [at_digit a (by omega),at_digit a (by omega),at_small t k (by omega),
    at_small t 0 (by omega)]

theorem right_same {t : Kind} {k : Nat} (hk : Chosen t k) (i : Edge) :
    letter t k (right t k i)=letter t 0 (right t 0 i) := by
  by_cases h : small t=true
  · rw [hk h]
  have hd : 11≤d t k ∧ 11≤d t 0 := by simp [d,h]
  unfold right
  split
  · split
    · exact right_same_aux (by decide) (by decide)
    rw [at_small _ _ (by omega),at_small t 0 (by omega)]
  split
  · exact right_same_aux (by decide) (by decide)
  rw [at_small _ _ (by omega),at_small t 0 (by omega)]

private theorem short_same {t : Kind} {k q r : Nat} (lt : q<r)
    (hr : r≤d t k) (hr' : r≤d t 0) (p : Level) (x : Code) :
    inside t k p q r x=inside t 0 p q r x := by
  unfold inside
  rw [in_zero p x (by omega),in_zero (k:=0) p x (by omega)]

theorem gap_same {t : Kind} {k : Nat} (hk : Chosen t k) (i : Edge)
    (p : Level) (hp : 0<p.val) (x : Code) :
    inside t k p (left t i) (right t k i) x=
      inside t 0 p (left t i) (right t 0 i) x := by
  by_cases h : small t=true
  · rw [hk h]
  have opt : t=1 ∨ t=3 :=
    (by decide +kernel : ∀ j : Kind, ¬small j=true → j=1 ∨ j=3) t h
  have hd : 11≤d t k ∧ 11≤d t 0 := by simp [d,h]
  rcases opt with rfl | rfl
  · simp only [left,right,show u 1=1 from rfl,↓reduceIte]
    split
    · exact (six_tail k p x).trans (six_tail 0 p x).symm
    exact short_same (by omega) (by omega) (by omega) p x
  simp only [left,right,show u 3=2 from rfl,show ¬(2:Nat)=1 by decide,↓reduceIte]
  split
  · rename_i h3
    subst i
    exact (eight_tail k p x hp).trans (eight_tail 0 p x hp).symm
  exact short_same (by omega) (by omega) (by omega) p x

end IMark.Driven.Fifth.Stair
