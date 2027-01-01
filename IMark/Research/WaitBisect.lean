import IMark.Research.WaitSlopeTest

/-!
# Finding the optimum to an isolating precision

The state graph is reused by every comparison. Equality at a split
point does not require a special termination case.
-/

namespace IMark.Driven.Joint.Slope

variable {b : Nat} {Q : Type} {F : Nat → Nat}

namespace Search

/-- One comparison splits an interval of width 2^(k+1) into two
equal halves. Either answer is allowed when the probe is exact. -/
def divide (go : Nat → Bool) : Nat → Nat → Nat
  | _,0 => 0
  | l,k+1 =>
    if go (l+2^k) then 2^k+divide go (l+2^k) k else divide go l k

theorem locate {go : Nat → Bool} {q target : Nat}
    (judge : ∀ x, if go x then x*q≤target else target≤x*q)
    (l k : Nat) (lo : l*q≤target) (hi : target≤(l+2^k)*q) :
    (l+divide go l k)*q≤target ∧ target≤(l+divide go l k+1)*q := by
  induction k generalizing l with
  | zero => simpa only [divide,Nat.pow_zero,Nat.add_zero] using And.intro lo hi
  | succ k ih =>
    have mid := judge (l+2^k)
    rw [divide]
    split
    · rename_i yes
      rw [ite_eq_left yes] at mid
      have eq : l+2^(k+1)=l+2^k+2^k := by rw [Nat.pow_succ];omega
      rw [eq] at hi
      rw [← Nat.add_assoc]
      exact ih _ mid hi
    rename_i no
    rw [ite_eq_right no] at mid
    exact ih l lo mid

end Search

variable (A : Reader b Q) [DecidableEq Q]

theorem fast_order (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (hi : Bool) (r : Rate) : fastTest A hi r=true ↔ Beats hi r (endpoint A hi) := by
  obtain ⟨mem,best⟩ := endpoint_spec A hb read hi
  rw [fastTest_eq_test A hb read,test,List.all_eq_true]
  constructor
  · exact fun h => of_decide_eq_true (h _ mem)
  intro e s hs
  exact decide_eq_true (e.trans (best _ hs) (rates_pos A _ mem))

def precision := b^(2*A.states.length)

def probes := (b^(3*A.states.length)).log2+1

/-- True sends the search to the right half. -/
def go (hi : Bool) (x : Nat) :=
  if hi then !(fastTest A true (x,precision A))
  else fastTest A false (x,precision A)

def left (hi : Bool) := Search.divide (go A hi) 0 (probes A)

private theorem compare (hb : 1<b) (read : A.Reads (fun a c => F a=c))
    (hi : Bool) (x : Nat) :
    if go A hi x then x*(endpoint A hi).2≤(endpoint A hi).1*precision A
    else (endpoint A hi).1*precision A≤x*(endpoint A hi).2 := by
  cases hi <;> simp only [go, Bool.false_eq_true,ite_false,ite_true]
  · have cond := fast_order A hb read false (x,precision A)
    simp only [Beats,Bool.false_eq_true,ite_false] at cond
    rw [Nat.mul_comm (precision A)] at cond
    split
    · exact cond.mp (by assumption)
    rename_i no
    exact Nat.le_of_not_ge (fun h => no (cond.mpr h))
  have cond := fast_order A hb read true (x,precision A)
  simp only [Beats,ite_true] at cond
  rw [Nat.mul_comm (precision A)] at cond
  split
  · rename_i h
    apply Nat.le_of_not_ge
    intro bad
    have yes := cond.mpr bad
    simp [yes] at h
  rename_i h
  exact cond.mp (by cases e : fastTest A true (x,precision A) <;> simp_all)

theorem left_spec (hb : 1<b) (read : A.Reads (fun a c => F a=c)) (hi : Bool) :
    left A hi*(endpoint A hi).2≤(endpoint A hi).1*precision A ∧
    (endpoint A hi).1*precision A≤(left A hi+1)*(endpoint A hi).2 := by
  have ⟨num,den,_⟩ := endpoint_size A hb read hi
  have e : (endpoint A hi).1*precision A ≤ b^(3*A.states.length) := by
    rw [show 3*A.states.length=A.states.length+2*A.states.length by omega,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt num)
  have p : b^(3*A.states.length)<2^probes A := Nat.lt_log2_self
  have h := Search.locate (compare A hb read hi) 0 (probes A) (by simp)
    (Nat.le_trans e (Nat.le_trans (Nat.le_of_lt p) (by
      rw [Nat.zero_add];exact Nat.le_mul_of_pos_right _ den)))
  simpa only [left,Nat.zero_add] using h

omit [DecidableEq Q] in
theorem gap (hb : 1<b) : (b^A.states.length-1)*(b^A.states.length-1)<precision A := by
  have h : 0<b^A.states.length := Nat.pow_pos (by omega)
  have m := Nat.mul_le_mul_right (b^A.states.length-1)
    (Nat.sub_le (b^A.states.length) 1)
  rw [precision,show 2*A.states.length=A.states.length+A.states.length by omega,Nat.pow_add]
  exact Nat.lt_of_le_of_lt m (Nat.mul_lt_mul_of_pos_left (by omega) h)

end IMark.Driven.Joint.Slope
