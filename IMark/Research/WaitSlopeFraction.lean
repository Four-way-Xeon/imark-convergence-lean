import IMark.Research.WaitSlope

/-!
# Finding a simplest fraction in a closed interval

If an integer lies in the interval, take the least such integer.
Otherwise subtract the common integer part and invert the interval.
For any witness x/y, one step changes the witness to y/(x mod y).
The measure y*(x mod y) more than halves at every such step, giving
a fuel bound logarithmic in the denominator.
-/

namespace IMark.Driven.Joint.Slope.Fraction

variable {a b c d x y m r f : Nat}

/-- The value at zero fuel is arbitrary. The correctness theorem
ensures that it cannot be consulted with sufficient fuel. -/
def scan : Nat → Nat → Nat → Nat → Nat → Rate
  | 0,_,_,_,_ => (0,1)
  | k+1,a,b,c,d =>
    let n := a/b
    if n*b=a then (n,1)
    else if (n+1)*d ≤ c then (n+1,1)
    else
      let t := scan k d (c-n*d) b (a-n*b)
      (n*t.1+t.2,t.1)

/-- In the input interval, with both coordinates bounded by those
of the witness x/y. Fractions need not be reduced. -/
structure Good (a b c d x y : Nat) (s : Rate) : Prop where
  pos : 0 < s.2
  left : a*s.2 ≤ s.1*b
  right : s.1*d ≤ c*s.2
  num : s.1 ≤ x
  den : s.2 ≤ y

private theorem lower (hb : 0 < b) (lo : a*y ≤ x*b) (h : m*b ≤ a) :
    m*y ≤ x := by
  have e := Nat.le_trans (Nat.mul_le_mul_right y h) lo
  rw [Nat.mul_right_comm] at e
  exact Nat.le_of_mul_le_mul_right e hb

private theorem above (hy : 0 < y) (lo : a*y ≤ x*b) (h : m*b < a) :
    m*y < x := by
  have e := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h hy) lo
  rw [Nat.mul_right_comm] at e
  exact Nat.lt_of_mul_lt_mul_right e

private theorem below (hy : 0 < y) (hi : x*d ≤ c*y) (h : c < (m+1)*d) :
    x < (m+1)*y := by
  have e := Nat.lt_of_le_of_lt hi (Nat.mul_lt_mul_of_pos_right h hy)
  rw [Nat.mul_right_comm (m+1)] at e
  exact Nat.lt_of_mul_lt_mul_right e

private theorem upper (hy : 0 < y) (hi : x*d ≤ c*y) (h : m*y ≤ x) :
    m*d ≤ c := by
  have e := Nat.le_trans (Nat.mul_le_mul_right d h) hi
  rw [Nat.mul_right_comm] at e
  exact Nat.le_of_mul_le_mul_right e hy

private theorem inside (hd : 0 < d) (hi : x*d ≤ c*y) (h : m*y < x) :
    m*d < c := by
  have e := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h hd) hi
  rw [Nat.mul_right_comm] at e
  exact Nat.lt_of_mul_lt_mul_right e

/-- The reciprocal step reverses the order of the endpoints. -/
private theorem invert (l : m*b ≤ a) (u : m*d ≤ c) :
    (a*y ≤ (m*y+r)*b ∧ (m*y+r)*d ≤ c*y) ↔
    (d*r ≤ y*(c-m*d) ∧ y*(a-m*b) ≤ b*r) := by
  have left := Nat.mul_le_mul_left y l
  have right := Nat.mul_le_mul_left y u
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_right_comm m y b,Nat.mul_right_comm m y d,
    Nat.mul_comm (m*b) y,Nat.mul_comm (m*d) y,Nat.mul_comm a y,Nat.mul_comm c y,
    Nat.mul_comm r b,Nat.mul_comm r d,Nat.mul_sub,Nat.mul_sub]
  omega

theorem decrease (pos : 0 < r) (lt : r < y) :
    2*(r*(y%r)) < y*r := by
  have a := Nat.mod_lt y pos
  have b := Nat.le_mul_of_pos_right r (Nat.div_pos (Nat.le_of_lt lt) pos)
  have c := Nat.div_add_mod y r
  have half : 2*(y%r) < y := by omega
  rw [Nat.mul_left_comm 2,Nat.mul_comm y r]
  exact Nat.mul_lt_mul_of_pos_left half pos

private theorem enough (pos : 0 < r) (lt : r < y) (small : y*r < 2^f) :
    0 < f ∧ r*(y%r) < 2^(f-1) := by
  have h := decrease pos lt
  cases f with
  | zero => rw [Nat.pow_zero] at small; omega
  | succ k =>
    rw [Nat.pow_succ] at small
    exact ⟨Nat.succ_pos _,by rw [Nat.add_sub_cancel];omega⟩

theorem scan_good (f : Nat) (hb : 0 < b) (hd : 0 < d) (hy : 0 < y)
    (lo : a*y ≤ x*b) (hi : x*d ≤ c*y) (small : y*(x%y) < 2^f) :
    Good a b c d x y (scan (f+1) a b c d) := by
  induction f using Nat.strongRecOn generalizing a b c d x y with
  | ind f ih =>
    let m := a/b
    have left : m*b ≤ a := Nat.div_mul_le_self _ _
    have floor := lower hb lo left
    have right := upper hy hi floor
    have bound := Nat.le_trans (Nat.le_mul_of_pos_right m hy) floor
    rw [scan]
    dsimp only
    split
    · rename_i exactLeft
      exact ⟨Nat.zero_lt_one,by simpa only [Nat.mul_one] using Nat.le_of_eq exactLeft.symm,
        by simpa only [Nat.mul_one] using right,bound,hy⟩
    rename_i notExact
    have strict : m*b < a := Nat.lt_of_le_of_ne left notExact
    have up := above hy lo strict
    split
    · rename_i next
      have prev := Nat.lt_mul_div_succ a hb
      rw [Nat.mul_comm] at prev
      exact ⟨Nat.zero_lt_one,by simpa only [Nat.mul_one] using Nat.le_of_lt prev,
        by simpa only [Nat.mul_one] using next,
        Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hy) up,hy⟩
    rename_i noInteger
    have inRange := below hy hi (Nat.lt_of_not_ge noInteger)
    have div : x/y=m := Nat.div_eq_of_lt_le floor inRange
    have posRight := inside hd hi up
    have expand : x=m*y+x%y := by
      have h := Nat.div_add_mod x y
      rw [div,Nat.mul_comm] at h
      exact h.symm
    have rem : 0 < x%y := by omega
    obtain ⟨positive,less⟩ := enough rem (Nat.mod_lt _ hy) small
    have inner := (invert (y:=y) (r:=x%y) left right).mp (by rw [← expand]; exact ⟨lo,hi⟩)
    have child := ih (f-1) (by omega)
      (Nat.sub_pos_of_lt posRight) (Nat.sub_pos_of_lt strict) rem inner.1 inner.2 less
    rw [show f-1+1=f by omega] at child
    have positiveNum : 0 < (scan f d (c-m*d) b (a-m*b)).1 := by
      have h := child.left
      have yPos := Nat.mul_pos hd child.pos
      exact Nat.pos_of_mul_pos_right (Nat.lt_of_lt_of_le yPos h)
    have step := (invert left right).mpr ⟨child.left,child.right⟩
    exact ⟨positiveNum,step.1,step.2,
      Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left m child.num) child.den)
        (Nat.le_of_eq expand.symm),child.num⟩

end IMark.Driven.Joint.Slope.Fraction
