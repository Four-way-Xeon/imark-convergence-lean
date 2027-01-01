import IMark.Research.RayWeightCylinder
import IMark.Research.GrowthBadDigit
import IMark.Research.RayAutomatic

/-!
# Repeated errors of every automatic outcome predictor on every progression

Suppose one nonzero residue class has unbounded projection weights.
For any progression of positive step, any base and any automatic
predictor of its true outcomes, errors occur with bounded gaps on
arbitrarily long intervals arbitrarily far out. The error witnesses
can all be chosen at sample indices divisible by five.
-/

namespace IMark.Long.OffsetGrid.WeightPrefix

open Complexity GrowthBad Rank ConePhase IMark.GrowthScale

variable {u v r b d a : Nat} {F : Nat → Nat}

private theorem full (b : Nat) : Interior b (fun _ => True) := by
  refine ⟨1,2,by decide,by decide,?_⟩
  intro i x y _ lt _ N
  exact ⟨N,Nat.le_refl _,x*b^N,Nat.le_refl _,Nat.mul_le_mul_right _ (Nat.le_of_lt lt),trivial⟩

/-- One prediction occurs on a regular grid in the every-fifth sample. -/
private theorem prediction (hb : 1 < b) (aut : Automatic b F) (test : Nat → Prop) :
    ∃ B p h c, 1 < B ∧ 0 < p ∧
      AutomaticGrid.Grid B (fun n => (test (F (5*n)) ↔ c=true)) p h := by
  classical
  let P (i n : Nat) := test (F (5*n)) ↔ i=0
  have cover (n : Nat) (_ : True) : ∃ i, i < 2 ∧ P i n := by
    by_cases hit : test (F (5*n))
    · exact ⟨0,by decide,iff_of_true hit rfl⟩
    exact ⟨1,by decide,iff_of_false hit (by decide)⟩
  obtain ⟨i,_,inside⟩ := (full b).piece hb P cover
  let Y (n : Nat) := if test (F (5*n)) then 1 else 0
  have input : Automatic b Y := by
    apply ((Readable.from_machine aut test).times (by decide : 0 < 5)).machine
    intro x y eq
    by_cases hit : test (F (5*x))
    · simp [Y,hit,eq.mp hit]
    simp [Y,hit,mt eq.mpr hit]
  obtain ⟨e,p,h,he,hp,hits⟩ := AutomaticGrid.grid hb (by decide : 0 < 1)
    (by decide : 0 < 1) (fun _ y => (y=1 ↔ i=0))
    (by intro n _;simp [P,Y]) inside input
  refine ⟨b^e,p,h,decide (i=0),Nat.one_lt_pow (by omega) hb,hp,?_⟩
  simpa only [decide_eq_true_eq] using hits

/-- The upper bound C on the distance to an error is independent of
both the requested interval length and the minimum starting position. -/
def RecurringErrors (u v d a : Nat) (F : Nat → Nat) (test : Nat → Prop) :=
  ∃ C, ∀ A L, ∃ x, A ≤ x ∧ ∀ y, x ≤ y → y ≤ x+L →
    ∃ z, y ≤ z ∧ z ≤ y+C ∧ 5 ∣ z ∧
      ¬ (test (F z) ↔ value u v (d*z+a)=0)

theorem errors (g : Star u v) (high : Heavy u v r) (hr : 0 < r)
    (hb : 1 < b) (aut : Automatic b F) (test : Nat → Prop) (hd : 0 < d) (a : Nat) :
    RecurringErrors u v d a F test := by
  obtain ⟨B,p,h,c,base,hp,grid⟩ := prediction hb aut test
  let T := B^h
  have pos : 0 < T := Nat.pow_pos (by omega)
  refine ⟨10*T,?_⟩
  intro A L
  obtain ⟨k,n,tall,lo,hi,constant⟩ := samples g high hr base hp
    (Nat.mul_pos hd (by decide : 0 < 5)) (Nat.dvd_mul_left _ _) a (h+A) (L+2*T) (!c)
  have peak := Nat.lt_pow_self (n := k) base
  have wide := Nat.le_mul_of_pos_left (B^k) hp
  refine ⟨5*n,by omega,?_⟩
  intro y low top
  let j := (y/5)/T+1
  have left : y/5 < j*T := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have right : (j+1)*T ≤ y/5+2*T := by
    have := (Nat.le_div_iff_mul_le pos).mp (Nat.le_refl (y/5/T))
    unfold j
    rw [Nat.succ_mul,Nat.succ_mul]
    omega
  have eq : B^(k-h)*T=B^k := by unfold T;rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have bot : p*B^(k-h) ≤ j := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc,eq]
    omega
  have up : j < (p+1)*B^(k-h) := by
    apply (Nat.mul_lt_mul_right pos).mp
    rw [Nat.mul_assoc,eq]
    rw [Nat.succ_mul] at right
    omega
  obtain ⟨i,start,stop,read⟩ := grid _ _ bot up
  change j*T ≤ i at start
  change i < (j+1)*T at stop
  refine ⟨5*i,by omega,by omega,by omega,?_⟩
  have real := constant i (by omega) (by omega)
  rw [Nat.mul_assoc d 5 i] at real
  intro agree
  have clash := read.symm.trans (agree.trans real)
  cases c <;> simp at clash

theorem sampled (g : Star u v) (high : Heavy u v r) (hr : 0 < r)
    (hb : 1 < b) (hd : 0 < d) (a : Nat) :
    ¬ Automatic b (fun n => RayAutomatic.labels u v (d*n+a)) ∧
    ¬ Automatic b (fun n => value u v (d*n+a)) := by
  constructor
  · intro aut
    obtain ⟨_,err⟩ := errors g high hr hb aut (·=0) hd a
    obtain ⟨x,_,many⟩ := err 0 0
    obtain ⟨z,_,_,_,wrong⟩ := many x (Nat.le_refl _) (by omega)
    exact wrong (RayAutomatic.labels_zero _ _ _)
  intro aut
  obtain ⟨_,err⟩ := errors g high hr hb aut (·=0) hd a
  obtain ⟨x,_,many⟩ := err 0 0
  obtain ⟨z,_,_,_,wrong⟩ := many x (Nat.le_refl _) (by omega)
  exact wrong Iff.rfl

end IMark.Long.OffsetGrid.WeightPrefix
