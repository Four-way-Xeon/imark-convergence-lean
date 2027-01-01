import IMark.Research.RaySixPowers

/-!
# An obstruction to digit recognition from two adjacent valuations

Take p and q to be 2 and 3 in either order. Suppose a predicate is
constant on large numbers prime to pq and, on large numbers prime
to q, changes truth value after each multiplication by p. Any base
in which the predicate is recognizable must be a power of p.

The proof constructs one common suffix for two prefixes divisible
by q. The two completed words have adjacent p-adic orders, and their
remaining factors are large and prime to pq. No base-change theorem
is used.
-/

namespace IMark.Long.SixWaves.Digits

open GrowthBad

variable {p q b t r x y l g A : Nat} {P : Nat → Prop}

private theorem split_factor (hp : 1 < p) (pos : 0 < x) :
    ∃ t z, x=p^t*z ∧ ¬p ∣ z := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases d : p ∣ x
    · obtain ⟨z,eq⟩ := d
      have large : 0 < z := by
        by_cases h : z = 0
        · rw [h,Nat.mul_zero] at eq;omega
        omega
      have small : z < x := by
        rw [eq]
        simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp large
      obtain ⟨t,w,e,u⟩ := ih z small large
      exact ⟨t+1,w,by rw [eq,e,Nat.pow_succ',Nat.mul_assoc],u⟩
    exact ⟨0,x,by simp,d⟩

private theorem add_unit (d : p ∣ x) (u : ¬p ∣ y) : ¬p ∣ x+y := by
  intro h
  exact u (by simpa using Nat.dvd_sub h d)

private theorem suffix {m : Nat} (hp : 1 < p) (h : ¬q ∣ p^(t+2)) :
    ∃ z i, m+i=p^(t+1)*z ∧ ¬p ∣ z ∧ ¬q ∣ i ∧ i ≤ 3*p^(t+2) := by
  let u := p^(t+1)
  let w := p^(t+2)
  have uw : w = u*p := Nat.pow_succ _ _
  have le : u ≤ w := by rw [uw];exact Nat.le_mul_of_pos_right _ (by omega)
  let i := w-m%w+u
  let z := p*(m/w+1)+1
  have small : m%w < w := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have eq : m+i=u*z := by
    unfold z
    rw [Nat.mul_add,← Nat.mul_assoc,← uw,Nat.mul_succ,Nat.mul_one]
    have := Nat.div_add_mod m w
    unfold i
    omega
  have unit : ¬p ∣ z := add_unit (Nat.dvd_mul_right p _)
    (fun h => Nat.not_le_of_gt hp (Nat.le_of_dvd (by decide : 0 < 1) h))
  by_cases bad : q ∣ i
  · refine ⟨z+p,i+w,?_,?_,add_unit bad h,?_⟩
    · rw [← Nat.add_assoc,eq,Nat.mul_add _ z p,uw]
    · rw [Nat.add_comm]; exact add_unit (Nat.dvd_refl _) unit
    change i+w ≤ 3*w
    unfold i
    omega
  exact ⟨z,i,eq,unit,bad,by change i ≤ 3*w;unfold i;omega⟩

private theorem core {n m z i : Nat} (hp : 0 < p) (a : A ≤ x) (b : p^n ≤ m)
    (d : q ∣ x) (u : ¬q ∣ i) (e : m*x+i=p^n*z) : A ≤ z ∧ ¬q ∣ z := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := n) hp)
    rw [← e]
    exact Nat.le_trans (Nat.mul_le_mul b a) (Nat.le_add_right _ _)
  intro bad
  exact add_unit (Nat.dvd_mul_left_of_dvd d m) u
    (by rw [e];exact Nat.dvd_mul_left_of_dvd bad _)

private theorem adjacent (hp : 1 < p) (prime : p=2 ∨ p=3) (no : ¬q ∣ p^(t+2))
    (cl : ¬p ∣ l) (lg : 3*p^(t+2) < l)
    (a : A ≤ x) (d : q ∣ x) (d' : q ∣ y) (eq : y=x+p^t*g) (ug : ¬p ∣ g) :
    ∃ i z w, i < l ∧ l*x+i=p^(t+1)*z ∧ l*y+i=p^t*w ∧
      (A ≤ z ∧ ¬p ∣ z ∧ ¬q ∣ z) ∧ (A ≤ w ∧ ¬p ∣ w ∧ ¬q ∣ w) := by
  obtain ⟨z,i,e,u,v,hi⟩ := suffix (m := l*x) hp no
  let w := p*z+l*g
  have e' : l*y+i=p^t*w := by
    rw [eq,Nat.mul_add,Nat.add_right_comm,e,Nat.pow_succ,
      Nat.mul_assoc,Nat.mul_left_comm l]
    exact (Nat.mul_add _ _ _).symm
  have bound (n : Nat) (le : n ≤ t+2) : p^n ≤ l := by
    have := Nat.pow_le_pow_right (show 0 < p by omega) le
    omega
  obtain ⟨az,vz⟩ := core (by omega : 0 < p) a (bound _ (by omega)) d v e
  obtain ⟨aw,vw⟩ := core (by omega : 0 < p) (by omega : A ≤ y) (bound _ (by omega)) d' v e'
  have uw : ¬p ∣ w := add_unit (Nat.dvd_mul_right p _) (product_unit prime cl ug)
  exact ⟨i,z,w,by omega,e,e',⟨az,u,vz⟩,⟨aw,uw,vw⟩⟩

/-- The initial value may be true or false. -/
structure Alternates (p q A : Nat) (P : Nat → Prop) : Prop where
  seed : ∀ x y, A ≤ x → A ≤ y → ¬p ∣ x → ¬p ∣ y → ¬q ∣ x → ¬q ∣ y → (P x ↔ P y)
  step : ∀ x, A ≤ x → ¬q ∣ x → (P (p*x) ↔ ¬P x)

private theorem separate (other : q=2 ∨ q=3) (hp : 0 < p) (cop : ¬q ∣ p)
    (alt : Alternates p q A P) (ux : A ≤ x ∧ ¬p ∣ x ∧ ¬q ∣ x)
    (uy : A ≤ y ∧ ¬p ∣ y ∧ ¬q ∣ y) (t : Nat) :
    ¬(P (p^(t+1)*x) ↔ P (p^t*y)) := by
  have flip (n : Nat) (good : A ≤ n ∧ ¬p ∣ n ∧ ¬q ∣ n) (k : Nat) :
      P (p^(k+1)*n) ↔ ¬P (p^k*n) := by
    rw [Nat.pow_succ',Nat.mul_assoc]
    exact alt.step _ (Nat.le_trans good.1 (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp)))
      (product_unit other (power_unit other cop _) good.2.2)
  have same : P (p^t*x) ↔ P (p^t*y) := by
    induction t with
    | zero =>
      simp only [Nat.pow_zero,Nat.one_mul]
      exact alt.seed _ _ ux.1 uy.1 ux.2.1 uy.2.1 ux.2.2 uy.2.2
    | succ t ih => rw [flip x ux,flip y uy,ih]
  rw [flip x ux,same]
  intro e
  have h : ¬P (p^t*y) := fun bad => e.mpr bad bad
  exact h (e.mp h)

/-- If a bit alternates with the p-adic order away from multiples of q,
then its possible integer bases are powers of p. -/
theorem Alternates.base (alt : Alternates p q A P) (hb : 1 < b)
    (prime : p=2 ∨ p=3) (other : q=2 ∨ q=3) (cop : ¬q ∣ p)
    (auto : Readable b P) : ∃ k, b=p^k := by
  have hp : 1 < p := by omega
  obtain ⟨r,c,bc,uc⟩ := split_factor hp (by omega : 0 < b)
  by_cases one : c=1
  · exact ⟨r,by rw [bc,one,Nat.mul_one]⟩
  have big : 1 < c := by
    by_cases e : c=0
    · rw [e,Nat.mul_zero] at bc;omega
    omega
  obtain ⟨N,tag,read,step⟩ := auto
  obtain ⟨i,j,lt,_,same⟩ := Gaps.collision (fun i => tag (6*(A+i+1)))
  let x := 6*(A+i+1)
  let y := 6*(A+j+1)
  have xy : x < y := by unfold x y;omega
  obtain ⟨t,g,eg,ug⟩ := split_factor hp (by omega : 0 < y-x)
  let k := 3*p^(t+2)
  have high : 3*p^(t+2) < c^k := Nat.lt_pow_self big
  obtain ⟨s,z,w,hs,ez,ew,uz,uw⟩ := adjacent hp prime (power_unit other cop _)
    (power_unit prime uc _) high (by unfold x;omega : A ≤ x) (by unfold x;rcases other with rfl|rfl <;> omega)
    (by unfold y;rcases other with rfl|rfl <;> omega : q ∣ y) (by omega : y=x+p^t*g) ug
  have bk : b^k=p^(r*k)*c^k := by rw [bc,Nat.mul_pow,Nat.pow_mul p r k]
  have small : p^(r*k)*s < b^k := by
    rw [bk]
    exact Nat.mul_lt_mul_of_pos_left hs (Nat.pow_pos (by omega))
  have eq (m d n : Nat) (h : c^k*m+s=p^d*n) :
      b^k*m+p^(r*k)*s=p^(r*k+d)*n := by
    rw [bk,Nat.mul_assoc,← Nat.mul_add,h,← Nat.mul_assoc,Nat.pow_add]
  have e : P (b^k*x+p^(r*k)*s) ↔ P (b^k*y+p^(r*k)*s) :=
    read (append hb step same k _ small)
  rw [eq _ _ _ ez,eq _ _ _ ew,← Nat.add_assoc] at e
  exact False.elim (separate other (by omega) cop alt uz uw (r*k+t) e)

end IMark.Long.SixWaves.Digits
