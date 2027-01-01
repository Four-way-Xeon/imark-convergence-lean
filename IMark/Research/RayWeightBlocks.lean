import IMark.Research.RayWeightPrefix
import IMark.Research.RayAutomaticGrid
import IMark.Research.ConePhase

/-!
# Long runs of ordinary losing heaps inside every digit cylinder

An unbounded weight forces arbitrarily long losing runs on either
ordinary progression, in every positive prefix, in any integer base.
In particular even a grid obtained by grouping arbitrary digit blocks
cannot force a winning heap in every small cell on such a progression.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Rank ConePhase GrowthWeight IMark.GrowthScale.AutomaticGrid

variable {u v r t s b p D B R i j h x : Nat} {P : Nat → Prop}

theorem heavy_of_unbounded (high : Unbounded u v) : ∃ r, Heavy u v r := by
  apply Classical.byContradiction
  intro no
  have bound (k : Nat) : ∃ A, ∀ n, n%5 < k → weight u v n ≤ A := by
    induction k with
    | zero => exact ⟨0,by intros; omega⟩
    | succ k ih =>
      obtain ⟨A,old⟩ := ih
      have absent : ¬ Heavy u v k := fun h => no ⟨k,h⟩
      obtain ⟨C,all⟩ := Classical.not_forall.mp absent
      refine ⟨A+C,?_⟩
      intro n hn
      by_cases eq : n%5 = k
      · have le := Nat.le_of_not_gt (fun lt => all ⟨n,eq,lt⟩ : ¬ C < weight u v n)
        omega
      have := old n (by omega)
      omega
  obtain ⟨A,all⟩ := bound 5
  obtain ⟨n,gt⟩ := high A
  exact Nat.not_le_of_gt gt (all n (by omega))

/-- Choose which side of a heavy progression will be the given ordinary
residue. Unboundedness off the centre can rotate to any nonzero residue. -/
private theorem target (g : Star u v) (high : Unbounded u v) (ht : t=u ∨ t=v) :
    ∃ s, (s=u ∨ s=v) ∧ Heavy u v ((t+s)%5) := by
  obtain ⟨r,heavy⟩ := heavy_of_unbounded high
  have rule : 0 < u ∧ u < v ∧ u+v=5 := by unfold Star at g; omega
  by_cases zero : r=0
  · subst r
    refine ⟨5-t,by omega,?_⟩
    rwa [show (t+(5-t))%5=0 by omega]
  exact ⟨t,ht,heavy.units (by omega) (by omega) (by omega)⟩

private theorem down (eq : D = 2^i*3^j) (z : Zone u v (D*B) (D*R)) :
    Zone u v B R := by
  subst D
  induction i with
  | succ i ih =>
    rw [Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_assoc 2,Nat.mul_assoc 2] at z
    exact ih (z.half rfl (Nat.le_refl _))
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul] at z
    induction j with
    | zero => simpa using z
    | succ j ih =>
      rw [Nat.pow_succ',Nat.mul_assoc 3,Nat.mul_assoc 3] at z
      exact ih (z.third rfl (Nat.le_refl _))

/-- The constant E covers a small shift needed for the ordinary phase. -/
theorem quiet (g : Star u v) (high : Unbounded u v) (ht : t=u ∨ t=v)
    (hb : 1 < b) (hp : 0 < p) (L : Nat) :
    ∃ E, ∀ K, ∃ k B, K ≤ k ∧ p*b^k < B ∧ B ≤ (p+1)*b^k+E ∧
      ∀ n, B < n → n ≤ B+L → n%5=t → value u v n=0 := by
  obtain ⟨s,side,heavy⟩ := target g high ht
  obtain ⟨C,cover⟩ := windows hb hp 0
  let j := 2*(C*104+5*(L+5))+30
  let E := 5*3^j+104
  let R := GrowthWeight.radius (L+5) j
  let q := C*R+C*E
  refine ⟨E,?_⟩
  intro K
  obtain ⟨A,net⟩ := cover K
  obtain ⟨x,res,hw⟩ := heavy (3*(A+5*q)+13)
  have bound := weight_le u v x
  have zone := zone_of_weight (r := q) (x := x) g (by omega)
  obtain ⟨D,k,cap,large,win⟩ := net (x-5*q) (by omega)
  have one : D%5=1 := win.residue
  have pos : 0 < D := by omega
  have size : 2*(D*104+5*(L+5))+30 < 3^j := Nat.lt_of_le_of_lt
    (by unfold j; omega) (Nat.lt_pow_self (by decide : 1 < 3))
  obtain ⟨B,frame,lo,hi,eq⟩ := choose_base (x-5*q) (by omega : ¬ 5 ∣ D) pos size
  have first : p*b^k < B := (Nat.mul_lt_mul_left pos).mp (Nat.lt_of_le_of_lt win.low lo)
  have last : B ≤ (p+1)*b^k+E := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    exact Nat.le_trans hi (Nat.add_le_add_right (Nat.le_of_lt win.high) _)
  have sparse : Zone u v (D*B) (D*R) := by
    have left := Nat.mul_le_mul_right R cap
    have right := Nat.mul_le_mul_right E cap
    change D*B ≤ x-5*q+D*E at hi
    exact zone.sub (by unfold q at *;omega) (by unfold q at *;omega) eq
  obtain ⟨a,c,prod⟩ := win.smooth
  have lower := down prod sparse
  have strip : Zone u v (1*B) (1*GrowthWeight.radius (L+5) j) := by
    rw [Nat.one_mul,Nat.one_mul]
    exact lower
  rw [Nat.mul_mod,one,Nat.one_mul,Nat.mod_mod] at eq
  refine ⟨k,B,large,first,last,?_⟩
  intro n hn up tag
  let w := (n+s-B)/5
  have hs : 0 < s ∧ s < 5 := by unfold Star at g; omega
  have step : B+5*w = n+s := by unfold w; omega
  have good := frame.flanks g strip (by decide) (by omega) (t := w)
    (by omega) (by omega)
  rw [Nat.one_mul,step] at good
  rcases side with rfl|rfl
  · simpa using good.2
  simpa using good.1

/-- No grid of bounded cells can force even one winning heap on a
specified ordinary progression in every such cell. -/
theorem no_grid (g : Star u v) (high : Unbounded u v) (ht : t=u ∨ t=v)
    (hb : 1 < b) (hp : 0 < p) (A : Nat)
    (marks : ∀ n, A ≤ n → P n → n%5=t ∧ value u v n ≠ 0) :
    ¬ Grid b P p h := by
  intro hits
  let a := p*b^3
  have ap : 0 < a := Nat.mul_pos hp (Nat.pow_pos (by omega))
  let L := 2*b^h
  obtain ⟨E,often⟩ := quiet g high ht hb ap L
  obtain ⟨k,B,large,lo,hi,none⟩ := often (h+E+L+A)
  let y := B/b^h+1
  have pow : 0 < b^h := Nat.pow_pos (by omega)
  have left : B < y*b^h := (Nat.div_lt_iff_lt_mul pow).mp (Nat.lt_succ_self _)
  have right : (y+1)*b^h ≤ B+L := by
    have := (Nat.le_div_iff_mul_le pow).mp (Nat.le_refl (B/b^h))
    unfold y L
    rw [Nat.succ_mul,Nat.succ_mul]
    omega
  have wide : h+E+L+A < b^k := Nat.lt_of_le_of_lt large (Nat.lt_pow_self hb)
  have big : 3 < b^3 := Nat.lt_pow_self hb
  have bot : b^k ≤ a*b^k := Nat.le_mul_of_pos_left _ ap
  have upper := Nat.mul_le_mul_right (b^k) (show a+2 ≤ (p+1)*b^3 by
    unfold a;rw [Nat.succ_mul];omega)
  rw [Nat.add_mul] at upper hi
  have eq : b^(3+k-h)*b^h = b^3*b^k := by
    rw [← Nat.pow_add,← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have e₁ : p*b^(3+k-h) ≤ y := by
    apply Nat.le_of_mul_le_mul_right _ pow
    rw [Nat.mul_assoc,eq,← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_of_lt lo) (Nat.le_of_lt left)
  have e₂ : y < (p+1)*b^(3+k-h) := by
    apply (Nat.mul_lt_mul_right pow).mp
    rw [Nat.mul_assoc,eq,← Nat.mul_assoc]
    rw [Nat.succ_mul y] at right
    omega
  obtain ⟨n,l,r,hit⟩ := hits _ _ e₁ e₂
  obtain ⟨tag,bad⟩ := marks n (by omega) hit
  exact bad (none n (by omega) (by omega) tag)

end IMark.Long.OffsetGrid.WeightPrefix
