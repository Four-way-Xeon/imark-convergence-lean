import IMark.Research.TernaryShell

/-!
# Removing the finite set of dyadic multipliers

Suppose every interval contains a ternary gap for P. Inside any
specified cell one can fit a smaller cell whose dyadic projection
has such a gap, using two refinements to change units. Repeat this
for the finitely many dyadic exponents. The resulting cell cannot
be visited at all high scales.
-/

namespace IMark.Long.PebbleScale

open IMark.Ternary

variable {P : Nat → Prop} {a b c d U M : Nat}

/-- Fit an entire c-grid cell inside a dilate of [d*a,d*b]. -/
private theorem fit (ab : a < b) (hd : 0 < d) (hc : 0 < c) :
    ∃ r i : Nat, 0 < i ∧ d*a*3^r ≤ c*i ∧ c*(i+1) ≤ d*b*3^r := by
  let r := 2*c
  let x := d*a*3^r
  have big : 2*c < 3^r := Nat.lt_pow_self (by decide)
  have width : x+3^r ≤ d*b*3^r := by
    have le := Nat.mul_le_mul_right (3^r) (Nat.mul_le_mul_left d ab)
    rw [Nat.mul_succ, Nat.add_mul] at le
    have := Nat.le_mul_of_pos_left (3^r) hd
    unfold x
    omega
  refine ⟨r,x/c+1,Nat.succ_pos _,Nat.le_of_lt (Nat.lt_mul_div_succ x hc),?_⟩
  have := Nat.mul_div_le x c
  rw [Nat.mul_succ, Nat.mul_succ]
  omega

/-- A gap in one system of units contains a cell in the other. -/
private theorem one (nd : ND P) (ab : a < b) (hd : 0 < d) (hc : 0 < c) :
    ∃ r i N : Nat, a*3^r ≤ i ∧ i+1 ≤ b*3^r ∧
      ∀ j y : Nat, N ≤ j → d*i*3^j ≤ c*y → c*y ≤ d*(i+1)*3^j → ¬ P y := by
  obtain ⟨r,s,hs,ls,rs⟩ := fit ab hd hc
  obtain ⟨t,l,h,ll,lh,hh,N,gap⟩ := nd s (s+1) hs (by omega)
  obtain ⟨v,i,_,li,ri⟩ := fit lh hc hd
  refine ⟨r+t+v,i,N,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*(a*3^(r+t+v)) = d*a*3^r*3^t*3^v := by rw [Nat.pow_add,Nat.pow_add]; ac_rfl
      _ ≤ c*s*3^t*3^v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ls)
      _ = c*(s*3^t)*3^v := by rw [Nat.mul_assoc c]
      _ ≤ c*l*3^v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (Nat.le_of_lt ll))
      _ ≤ d*i := li
  · apply Nat.le_of_mul_le_mul_left _ hd
    calc
      d*(i+1) ≤ c*h*3^v := ri
      _ ≤ c*((s+1)*3^t)*3^v := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left c (Nat.le_of_lt hh))
      _ = c*(s+1)*3^t*3^v := by ac_rfl
      _ ≤ d*b*3^r*3^t*3^v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ rs)
      _ = d*(b*3^(r+t+v)) := by rw [Nat.pow_add,Nat.pow_add]; ac_rfl
  · intro j y hj lo hi
    apply gap (v+j) (by omega) y
    · rw [Nat.one_mul]
      apply Nat.le_of_mul_le_mul_left _ hc
      rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ li) lo
    · rw [Nat.one_mul]
      apply Nat.le_of_mul_le_mul_left _ hc
      rw [Nat.pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.le_trans hi (Nat.mul_le_mul_right _ ri)

private theorem several (nd : ND P) (ab : a < b) (hd : 0 < d) (U : Nat) :
    ∃ r i N : Nat, a*3^r ≤ i ∧ i+1 ≤ b*3^r ∧
      ∀ u j y : Nat, u ≤ U → N ≤ j → d*i*3^j ≤ 2^u*y →
        2^u*y ≤ d*(i+1)*3^j → ¬ P y := by
  induction U with
  | zero =>
    obtain ⟨r,i,N,hl,hr,h⟩ := one nd ab hd (show 0 < 2^0 by decide)
    exact ⟨r,i,N,hl,hr,fun u j y hu => by rw [show u = 0 by omega]; exact h j y⟩
  | succ U ih =>
    obtain ⟨r,i,N,hl,hr,h⟩ := ih
    obtain ⟨s,k,L,hk,hk',g⟩ := one nd (by omega : i < i+1)
      hd (Nat.pow_pos (n := U+1) (by decide : 0 < 2))
    refine ⟨r+s,k,N+L,?_,?_,?_⟩
    · rw [Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_right _ hl) hk
    · rw [Nat.pow_add, ← Nat.mul_assoc]
      exact Nat.le_trans hk' (Nat.mul_le_mul_right _ hr)
    · intro u j y hu hj lo hi
      by_cases e : u = U+1
      · subst u
        exact g j y (by omega) lo hi
      apply h u (s+j) y (by omega) (by omega)
      · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc d i]
        exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hk)) lo
      · rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_assoc d (i+1)]
        exact Nat.le_trans hi (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hk'))

/-- The unscaled set itself has an interval of ternary limit points. -/
theorem ShellDenseAt.interior (h : ShellDenseAt P d U M) (hd : 0 < d) : Interior P := by
  apply interior_iff.mpr
  intro nd
  obtain ⟨a,b,_,hb,hit⟩ := h
  obtain ⟨r,i,N,hl,hr,miss⟩ := several nd hb hd U
  obtain ⟨R,all⟩ := hit r N
  obtain ⟨y,u,j,_,_,p,hu,hj,lo,hi⟩ := all R (by omega) i hl hr
  exact miss u j y hu hj (Nat.le_of_lt lo) (Nat.le_of_lt hi) p

theorem ShellDense.interior (h : ShellDense P d U) (hd : 0 < d) : Interior P := by
  obtain ⟨M,hm⟩ := h
  exact hm.interior hd

end IMark.Long.PebbleScale
