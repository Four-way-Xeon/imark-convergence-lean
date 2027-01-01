import IMark.Research.RayStateSharp

/-!
# Aligned discrepancies for two-prime parity, with no game hypotheses

Take two blocks of b^k entries, at positive prefixes 6A·i and 6A·j.
If 1944 A² (j-i) < (bc)^k, the parity letters disagree at a common
offset divisible by A. Here c | b and c is prime to six. No high-weight
interval or convergence assumption is needed for this arithmetic word.
-/

namespace IMark.Long.OffsetGrid.StateCost

open GrowthParity WeightBase WeightPair

variable {A b c B d H p k m t L : Nat}

def charge (A : Nat) := 6*(18*A)^2

private theorem small_prime (pos : 0 < H) (small : d^2*H < B^2) :
    ∃ p i z, (p=2 ∨ p=3) ∧ H=p^i*z ∧ ¬p ∣ z ∧ d*p^i < B := by
  obtain ⟨w,⟨i,j,e⟩,a⟩ := decompose pos
  by_cases low : d*2^i < B
  · refine ⟨2,i,3^j*w,.inl rfl,by rw [e,Nat.mul_assoc],?_,low⟩
    have cop := ((by decide : Nat.Coprime 2 3).pow_right j).mul_right a.two
    exact fun h => by have := cop.eq_one_of_dvd h;omega
  refine ⟨3,j,2^i*w,.inr rfl,by rw [e];ac_rfl,?_,?_⟩
  · have cop := ((by decide : Nat.Coprime 3 2).pow_right i).mul_right a.three
    exact fun h => by have := cop.eq_one_of_dvd h;omega
  apply Nat.lt_of_not_ge
  intro high
  have le : B^2 ≤ d^2*(2^i*3^j) := by
    rw [Nat.pow_two,Nat.pow_two d,show d*d*(2^i*3^j)=d*2^i*(d*3^j) by ac_rfl]
    exact Nat.mul_le_mul (by omega) high
  have cap : 2^i*3^j ≤ H := by rw [e];exact Nat.le_mul_of_pos_right _ a.pos
  exact Nat.not_le_of_gt small (Nat.le_trans le (Nat.mul_le_mul_left _ cap))

private theorem strip (hb : 1 < b) (a : Admits b c) (pt : 0 < t)
    (short : charge A*t < (b*c)^k) :
    ∃ p i z, (p=2 ∨ p=3) ∧ 6*b^k*t=p^i*z ∧ ¬p ∣ z ∧ 18*A*p^i < b^k := by
  obtain ⟨m,e⟩ := a.divides
  have pm : 0 < m := by
    by_cases zero : m=0
    · rw [zero,Nat.mul_zero] at e;omega
    omega
  have pos : 0 < 6*m^k*t := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos pm)) pt
  have lt : (18*A)^2*(6*m^k*t) < (b^k)^2 := by
    have grow := Nat.mul_lt_mul_of_pos_right short (Nat.pow_pos (n := k) pm)
    have lhs : charge A*t*m^k=(18*A)^2*(6*m^k*t) := by unfold charge;ac_rfl
    have rhs : (b*c)^k*m^k=(b^k)^2 := by
      rw [Nat.mul_pow,Nat.mul_assoc,← Nat.mul_pow,← e,Nat.pow_two (b^k)]
    rwa [lhs,rhs] at grow
  obtain ⟨p,i,z,prime,eq,unit,small⟩ := small_prime pos lt
  refine ⟨p,i,z*c^k,prime,?_,?_,small⟩
  · rw [← Nat.mul_assoc,← eq,e,Nat.mul_pow];ac_rfl
  have cop : Nat.Coprime p c := by rcases prime with rfl|rfl;exact a.two;exact a.three
  exact fun dv => unit ((cop.pow_right k).dvd_of_dvd_mul_right dv)

private theorem near (pd : 0 < d) (L : Nat) :
    ∃ r, r%6=1 ∧ L < d*r ∧ d*r ≤ L+6*d := by
  let q := (L+5*d)/(6*d)
  have lo : 6*d*q ≤ L+5*d := Nat.mul_div_le _ _
  have hi : L+5*d < 6*d*(q+1) := Nat.lt_mul_div_succ _ (by omega)
  rw [Nat.mul_succ] at hi
  have e : d*(6*q+1)=6*d*q+d := by rw [Nat.mul_succ,← Nat.mul_assoc,Nat.mul_comm d 6]
  exact ⟨6*q+1,by omega,by rw [e];omega,by rw [e];omega⟩

/-- At most one of the two primes divides the index. -/
def Probe (m : Nat) := ¬2 ∣ m ∨ ¬3 ∣ m

/-- The multiplier A need not be prime to six. -/
theorem pure_discrepancy (hb : 1 < b) (a : Admits b c) (pa : 0 < A) (pt : 0 < t)
    (short : charge A*t < (b*c)^k) (L : Nat) :
    ∃ y, L < y ∧ A*y < A*L+b^k ∧ Probe y ∧ Probe (y+6*b^k*t) ∧
      odd (A*y) ≠ odd (A*(y+6*b^k*t)) := by
  obtain ⟨p,i,z,prime,eq,unit,small⟩ := strip hb a pt short
  have pp : 0 < p := by omega
  have power : 0 < p^i := Nat.pow_pos pp
  obtain ⟨r,h,lo,hi⟩ := near (Nat.pow_pos (n := i+1) pp) L
  have core' := other_core prime (by rw [Nat.mul_assoc];exact Nat.dvd_mul_right _ _) eq unit h
  have pr : 0 < r := by omega
  have rr : 0 < p*r := Nat.mul_pos pp pr
  have one : odd (p*r)=true := by
    rw [flip prime rr (Nat.dvd_mul_right _ _),Nat.mul_div_cancel_left _ pp,
      core pr (by omega) (by omega)]
    rfl
  have two : odd (p*r+z)=false := core (by omega) core'.1 core'.2
  refine ⟨p^(i+1)*r,lo,?_,?_,?_,?_⟩
  · have grow := Nat.mul_le_mul_left A hi
    rw [Nat.mul_add] at grow
    have limit : A*(6*p^(i+1)) ≤ 18*A*p^i := by
      rw [Nat.pow_succ,show A*(6*(p^i*p))=6*A*p^i*p by ac_rfl]
      have := Nat.mul_le_mul_left (6*A*p^i) (by omega : p ≤ 3)
      rw [Nat.mul_assoc 6,Nat.mul_assoc 18] at *
      omega
    omega
  · rcases prime with rfl|rfl
    · exact .inr (fun dv => (by omega : ¬3 ∣ r)
        (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left dv))
    exact .inl (fun dv => (by omega : ¬2 ∣ r)
      (((by decide : Nat.Coprime 2 3).pow_right _).dvd_of_dvd_mul_left dv))
  · rw [Nat.pow_succ,Nat.mul_assoc,eq,← Nat.mul_add]
    rcases prime with rfl|rfl
    · exact .inr (fun dv => core'.2
        (((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left dv))
    exact .inl (fun dv => core'.1
      (((by decide : Nat.Coprime 2 3).pow_right _).dvd_of_dvd_mul_left dv))
  intro same
  have original := (odd_cancel pa (by omega) (by omega)).mp same
  rw [Nat.pow_succ,Nat.mul_assoc,eq,← Nat.mul_add] at original
  have bad := (odd_cancel power rr (by omega)).mp original
  rw [one,two] at bad
  contradiction

end IMark.Long.OffsetGrid.StateCost
