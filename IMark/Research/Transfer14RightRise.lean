import IMark.Research.ScaleTransfer
import IMark.Research.Density

/-!
# Strict increases of counts in multiplicative windows

For every base b ≥ 2 and every subset of the natural numbers, count
its members in [n,bn). The indices where this count rises have
interior in base b exactly when the original subset has interior.
The forward implication preserves the very same interval of visits.

If no rise occurs in a whole descending family of base-b cells,
a marked child forces its parent and two children cannot both be
marked. Interior supplies a descendant in each of two sibling cells.
-/

namespace IMark.GrowthScale

open Long.Density
open scoped Classical

variable {P : Nat → Prop} {b n m k a c : Nat}

noncomputable def flag (P : Nat → Prop) (n : Nat) := if P n then 1 else 0

/-- The number of marked positions in [n,bn). -/
noncomputable def shell (b : Nat) (P : Nat → Prop) (n : Nat) :=
  total (flag P) n ((b-1)*n)

def Rise (b : Nat) (P : Nat → Prop) (n : Nat) := shell b P n < shell b P (n+1)

theorem shell_step (hb : 1 < b) (P : Nat → Prop) (n : Nat) :
    shell b P n + total (flag P) (b*n) b = flag P n + shell b P (n+1) := by
  have e : n+(b-1)*n = b*n := by
    rw [Nat.sub_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_left n (by omega : 0 < b)
    omega
  have f : (b-1)*n+b = (b-1)*(n+1)+1 := by rw [Nat.mul_succ]; omega
  unfold shell
  rw [← e,← total_add,f,total]

theorem rise_iff (hb : 1 < b) :
    Rise b P n ↔ flag P n < total (flag P) (b*n) b := by
  unfold Rise
  have := shell_step hb P n
  omega

namespace Rise

private theorem marked_count (lo : a ≤ m) (hi : m < a+c) (hit : P m) :
    1 ≤ total (flag P) a c := by
  have e : c = (m-a)+(c-(m-a)) := by omega
  have f : c-(m-a) = (c-(m-a)-1)+1 := by omega
  conv => rhs; rw [e,total_add,f,show a+(m-a) = m by omega,total]
  rw [flag,ite_eq_left hit]
  omega

private theorem parent (hb : 1 < b) (hit : P m) (no : ¬ Rise b P (m/b)) : P (m/b) := by
  have lo := Nat.mul_div_le m b
  have hi := Nat.div_add_mod m b
  have rem := Nat.mod_lt m (by omega : 0 < b)
  have count := marked_count lo (by omega : m < b*(m/b)+b) hit
  rw [rise_iff hb] at no
  unfold flag at no count
  split at no <;> first | assumption | omega

private theorem pair (hb : 1 < b) (left : P (b*n)) (right : P (b*n+1)) : Rise b P n := by
  rw [rise_iff hb]
  have lim : flag P n ≤ 1 := by unfold flag; split <;> omega
  have e : b = (b-2+1)+1 := by omega
  conv => rhs; arg 3; rw [e]
  rw [total,total]
  have l : flag P (b*n) = 1 := by simp [flag,left]
  have r : flag P (b*n+1) = 1 := by simp [flag,right]
  omega

private theorem ancestor (hb : 1 < b)
    (none : ∀ k m, n*b^k ≤ m → m < (n+1)*b^k → ¬ Rise b P m)
    (lo : n*b^k ≤ m) (hi : m < (n+1)*b^k) (hit : P m) : P n := by
  induction k generalizing m with
  | zero =>
    simp at lo hi
    rwa [show n = m by omega]
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at lo hi
    have lower := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr lo
    have upper := (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr hi
    exact ih lower upper (parent hb hit (none _ _ lower upper))

private theorem descendant (full : Visits b P a c) (hb : 1 < b)
    (lo : a*b^k ≤ n) (hi : n+1 ≤ c*b^k) :
    ∃ j m, n*b^j ≤ m ∧ m < (n+1)*b^j ∧ P m := by
  have room := Nat.lt_pow_self (n := 2) hb
  have left : a*b^(k+2) < n*b^2+1 := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ lo)
  have right : n*b^2+2 < (n+1)*b^2 := by rw [Nat.succ_mul]; omega
  have bound : n*b^2+2 < c*b^(k+2) := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le right (Nat.mul_le_mul_right _ hi)
  obtain ⟨j,_,m,ml,mh,z⟩ := full _ _ _ left (by omega) bound 0
  refine ⟨2+j,m,?_,?_,z⟩
  · rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) ml
  rw [Nat.pow_add,← Nat.mul_assoc]
  exact Nat.lt_of_le_of_lt mh (Nat.mul_lt_mul_of_pos_right right (Nat.pow_pos (by omega)))

private theorem forced (full : Visits b P a c) (hb : 1 < b)
    (lo : a*b^k ≤ n) (hi : n+1 ≤ c*b^k)
    (none : ∀ j m, n*b^j ≤ m → m < (n+1)*b^j → ¬ Rise b P m)
    {y : Nat} (l : n*b ≤ y) (r : y < (n+1)*b) : P y := by
  have h₁ : a*b^(k+1) ≤ y := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lo) l
  have h₂ : y+1 ≤ c*b^(k+1) := by
    rw [Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.le_trans r (Nat.mul_le_mul_right _ hi)
  obtain ⟨j,m,ml,mh,z⟩ := descendant full hb h₁ h₂
  apply ancestor hb _ ml mh z
  intro i x xl xh
  apply none (1+i) x
  · rw [Nat.pow_add,Nat.pow_one,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_right _ l) xl
  rw [Nat.pow_add,Nat.pow_one,← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le xh (Nat.mul_le_mul_right _ r)

end Rise

theorem Visits.rise (full : Visits b P a c) (hb : 1 < b) :
    Visits b (Rise b P) a c := by
  intro r l h first lt last N
  apply Classical.byContradiction
  intro absent
  let n := l*b^N
  have size : n+1 ≤ h*b^N := Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by omega))
  have lo : a*b^(r+N) ≤ n := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_of_lt first)
  have hi : n+1 ≤ c*b^(r+N) := by
    rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.le_trans size (Nat.mul_le_mul_right _ (Nat.le_of_lt last))
  have none (k m : Nat) (ml : n*b^k ≤ m) (mh : m < (n+1)*b^k) : ¬ Rise b P m := by
    intro hit
    refine absent ⟨N+k,by omega,m,?_,?_,hit⟩
    · rwa [Nat.pow_add,← Nat.mul_assoc]
    rw [Nat.pow_add,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_of_lt mh) (Nat.mul_le_mul_right _ size)
  have off : ¬ Rise b P n := none 0 n (by simp) (by simp)
  have ask := @Rise.forced P b n (r+N) a c full hb lo hi none
  have e : (n+1)*b = b*n+b := by rw [Nat.succ_mul,Nat.mul_comm n]
  exact off (Rise.pair hb (ask (by rw [Nat.mul_comm]; omega) (by omega))
    (ask (by rw [Nat.mul_comm]; omega) (by omega)))

theorem Interior.rise (full : Interior b P) (hb : 1 < b) : Interior b (Rise b P) := by
  obtain ⟨a,c,pos,lt,h⟩ := full
  exact ⟨a,c,pos,lt,Visits.rise (a := a) (c := c) h hb⟩

private theorem some_mark (nonzero : 0 < total (flag P) a c) :
    ∃ m, a ≤ m ∧ m < a+c ∧ P m := by
  induction c generalizing a with
  | zero => simp [total] at nonzero
  | succ c ih =>
    rw [total] at nonzero
    by_cases hit : P a
    · exact ⟨a,by omega,by omega,hit⟩
    rw [flag,ite_eq_right hit,Nat.zero_add] at nonzero
    obtain ⟨m,lo,hi,z⟩ := ih nonzero
    exact ⟨m,by omega,by omega,z⟩

theorem rise_interior_iff (hb : 1 < b) : Interior b (Rise b P) ↔ Interior b P := by
  refine ⟨fun full => ?_,fun h => h.rise hb⟩
  apply full.rational (N := 0) (D := b) (E := b) hb
  intro n _ rise
  have more := (rise_iff hb).mp rise
  obtain ⟨m,lo,hi,hit⟩ := some_mark (Nat.lt_of_le_of_lt (Nat.zero_le _) more)
  exact ⟨b,1,m,by omega,by omega,by omega,by omega,hit,by omega,by omega⟩

end IMark.GrowthScale
