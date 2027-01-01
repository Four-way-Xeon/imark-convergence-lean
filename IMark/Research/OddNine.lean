import IMark.Research.OddSync

/-!
# Full synchronization for split odd steps, including multiples of nine

When one move t is divisible by three and the other s is not, a late
disagreement at an odd heap must propagate backwards in jumps of 2t.
Put q = (n-s)/2. In at most fifteen jumps, q-2s is eight times an odd
integer w. The true values at w, 2w, 4w, 8w are respectively 0, 1,
different from 1, and 1. This forces the true value at q to be 1,
which prevents disagreement at n. The argument does not depend on the
power of three dividing t.
-/

namespace IMark.Long.OddPulse.Nine

open Tracks

variable {u v s t L a n m q b : Nat} {f : Nat → Nat}

private structure Pair (u v s t : Nat) : Prop where
  choice : (s = u ∧ t = v) ∨ (s = v ∧ t = u)
  su : ¬3 ∣ s
  tt : 3 ∣ t
  os : ¬2 ∣ s
  ot : ¬2 ∣ t
  ls : s ≤ v
  lt : t ≤ v

private theorem ordinary (h : Extinct u v L) (g : Split u v)
    (hn : L+v ≤ n) (odd : ¬2 ∣ n) (unit : ¬3 ∣ n) : value u v n = 0 := by
  obtain ⟨hu,hv,ou,ov,_⟩ := g
  exact (real_zero_iff hu hv (by omega)).mpr
    ⟨h _ (by omega) (by omega), h _ (by omega) (by omega),
      fun e => by have := gate_dvd e; omega⟩

private theorem first {l : List Nat} (nz : mex l ≠ 0) : mex l = 1 ↔ 1 ∉ l := by
  constructor
  · intro e
    rw [← e]
    exact mex_not_mem _
  intro miss
  have : ¬ 1 < mex l := fun gt => miss (mem_of_lt_mex gt)
  omega

private theorem skip (r : Pair u v s t) (hf : Follows u v a f)
    (late : a+v ≤ n) (hit : f (n-s) = 1) : f n ≠ 1 := by
  intro e
  rw [hf _ late] at e
  have miss := (first (by omega : mex (f (n-v) :: f (n-u) :: divValues u v n) ≠ 0)).mp e
  rcases r.choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [hit] at miss

private theorem next (r : Pair u v s t) (hf : Follows u v a f)
    (late : a+v ≤ n) (nz : f n ≠ 0) (ls : f (n-s) ≠ 1) (lt : f (n-t) ≠ 1) :
    f n = 1 ↔ 1 ∉ divValues u v n := by
  rw [hf _ late] at nz ⊢
  rw [first nz]
  rcases r.choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [eq_comm,ls,lt]

private theorem half (even : 2 ∣ n) (unit : ¬3 ∣ n) :
    divValues u v n = [value u v (n/2)] := by
  simp [divValues,divisions,even,unit,show 0 < n by omega]

/-- At even heaps congruent to -s, both subtractions lead to zeros. -/
private theorem fixed (r : Pair u v s t) (hf : Follows u v a f)
    (z : ∀ k, b ≤ k → ¬2 ∣ k → ¬3 ∣ k → f k = 0)
    (late : a+v ≤ n) (large : b+v ≤ n) (even : 2 ∣ n) (res : 3 ∣ n+s) :
    f n = mex [0,0,value u v (n/2)] := by
  have ⟨choice,su,tt,os,ot,ls,lt⟩ := r
  have es := z (n-s) (by omega) (by omega) (by omega)
  have et := z (n-t) (by omega) (by omega) (by omega)
  rw [hf _ late,half even (by omega)]
  rcases choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [es,et]

private theorem force (h : Extinct u v L) (g : Split u v) (r : Pair u v s t)
    (large : 8*L+10*v ≤ q) (res : q%3 = s%3) (form : q%16 = (2*s+8)%16) :
    value u v q = 1 := by
  have ⟨_,su,tt,os,ot,ls,lt⟩ := r
  let w := (q-2*s)/8
  have eq : q = 8*w+2*s := by unfold w; omega
  have odd : ¬2 ∣ w := by unfold w; omega
  have run := real_follows g.pos g.lt 0
  have z (k : Nat) := @ordinary u v L k h g
  have zero : value u v w = 0 := ordinary h g (by omega) odd (by omega)
  have two : value u v (2*w) = 1 := by
    rw [fixed r run z (by omega) (by omega) (by omega) (by omega),
        show 2*w/2 = w by omega,zero]
    decide
  have four : value u v (4*w) ≠ 1 := by
    intro e
    rw [run _ (by omega),half (by omega) (by omega),show 4*w/2 = 2*w by omega,two] at e
    have miss := mex_not_mem [value u v (4*w-v),value u v (4*w-u),1]
    rw [e] at miss
    simp at miss
  have eight : value u v (8*w) = 1 := by
    rw [fixed r run z (by omega) (by omega) (by omega) (by omega),
        show 8*w/2 = 4*w by omega,first (by simp [mex_eq_zero_iff])]
    simp [Ne.symm four]
  have hit : value u v (q-s) ≠ 1 :=
    skip r run (by omega) (by rw [show q-s-s = 8*w by omega,eight])
  have et : value u v (q-t) = 0 := ordinary h g (by omega) (by omega) (by omega)
  have eh : value u v (q/2) = 0 := ordinary h g (by omega) (by omega) (by omega)
  rw [next r run (by omega) (h _ (by omega) (by omega)) hit (by omega),
      half (by omega) (by omega),eh]
  decide

/-- A forced 1 at q fixes the value of one follower at 2, and the
other follower's test for 1 depends only on exact division. -/
private theorem resolve (h : Extinct u v L) (g : Split u v) (r : Pair u v s t)
    (good : Good u v) (hf : Follows u v a f) (late : a+bitCost v L+4*v ≤ n)
    (eq : n=2*q+s) (tri : 3 ∣ n) (even : 2 ∣ q) (one : value u v q = 1) :
    f (n-s) = 2 ∧ f (n-t) ≠ 0 ∧ (f (n-t) = 1 ↔ 1 ∉ divValues u v (n-t)) := by
  have ⟨_,su,tt,os,ot,ls,lt⟩ := r
  have room : a+18*L+47*v ≤ n := by unfold bitCost at late; omega
  have z (k : Nat) (hk : a+bitCost v L ≤ k) (odd : ¬2 ∣ k) (unit : ¬3 ∣ k) :
      f k = 0 :=
    (h.agree g good hf hk).mpr (ordinary h g (by unfold bitCost at hk; omega) odd unit)
  have twice : f (n-s) = 2 := by
    rw [fixed r hf z (by omega) (by omega) (by omega) (by omega),
        show (n-s)/2 = q by omega,one]
    decide
  have before : f (n-t-t-s) = 1 := by
    have low : value u v (q-t) = 0 := ordinary h g (by omega) (by omega) (by omega)
    rw [fixed r hf z (by omega) (by omega) (by omega) (by omega),
        show (n-t-t-s)/2 = q-t by omega,low]
    decide
  have ht := skip r hf (by omega) before
  have hs := z (n-t-s) (by omega) (by omega) (by omega)
  have nz : f (n-t) ≠ 0 := fun e =>
    h _ (by omega) (by omega) ((h.agree g good hf (by omega)).mp e)
  exact ⟨twice,nz,next r hf (by omega) nz (by omega) ht⟩

private theorem finish (r : Pair u v s t) (hf : Follows u v a f)
    (late : a+v ≤ n) (odd : ¬2 ∣ n) (tri : 3 ∣ n)
    (left : f (n-s) = 2) (nz : f (n-t) ≠ 0) (right : f (n-t) ≠ 1) :
    f n = if value u v (n/3) = 0 then 1 else 0 := by
  have div : divValues u v n = [value u v (n/3)] := by
    simp [divValues,divisions,odd,tri,show 0 < n by omega]
  split
  · rename_i zero
    have nz' : f n ≠ 0 := fun e =>
      ((zero_iff hf late).mp e).2.2 (by simp [div,zero])
    rw [next r hf late nz' (by omega) right,div,zero]
    decide
  rename_i nonzero
  rw [zero_iff hf late,div]
  rcases r.choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [left,nz,Ne.symm nonzero]

private theorem stop (h : Extinct u v L) (g : Split u v) (r : Pair u v s t)
    (good : Good u v) (hf : Follows u v a f) (late : a+bitCost v L+4*v ≤ n)
    (odd : ¬2 ∣ n) (tri : 3 ∣ n) (form : ((n-s)/2)%16 = (2*s+8)%16) :
    f n = value u v n := by
  have ⟨_,_,_,os,_,ls,_⟩ := r
  have room : a+18*L+47*v ≤ n := by unfold bitCost at late; omega
  have eq : n=2*((n-s)/2)+s := by omega
  have even : 2 ∣ (n-s)/2 := by omega
  have one := force h g r (by omega) (by omega) form
  have run := real_follows g.pos g.lt a
  obtain ⟨fs,fn,ft⟩ := resolve h g r good hf late eq tri even one
  obtain ⟨gs,gn,gt⟩ := resolve h g r good run late eq tri even one
  by_cases free : 1 ∉ divValues u v (n-t)
  · have fe := ft.mpr free
    have ge := gt.mpr free
    rw [hf n (by omega),run n (by omega)]
    rcases r.choice with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rw [fs,gs,fe,ge]
  rw [finish r hf (by omega) odd tri fs fn (fun e => free (ft.mp e)),
      finish r run (by omega) odd tri gs gn (fun e => free (gt.mp e))]

private theorem reach (x t : Nat) (odd : ¬2 ∣ t) :
    ∃ i ≤ 15, x%16 = (i*t)%16 := by
  have table : ∀ a d : Fin 16, ¬2 ∣ d.val →
      ∃ j : Fin 16, a.val = (j.val*d.val)%16 := by decide +kernel
  obtain ⟨j,e⟩ := table ⟨x%16,by omega⟩ ⟨t%16,by omega⟩ (by simp only; omega)
  refine ⟨j,by omega,?_⟩
  change x%16 = (j.val*(t%16))%16 at e
  rw [Nat.mul_mod] at e ⊢
  simpa only [Nat.mod_mod] using e

private theorem forced_sum {p : Nat} (r : Pair u v s t)
    (hp : p = u ∨ p = v) (hq : q = u ∨ q = v) (tri : 3 ∣ p+q) :
    p+q = 2*t := by
  have ⟨choice,su,tt,_,_,_,_⟩ := r
  omega

private theorem back_twice (h : Extinct u v L) (g : Split u v) (r : Pair u v s t)
    (good : Good u v) (hf : Follows u v a f) (late : a+bitCost v L+2*v ≤ n)
    (odd : ¬2 ∣ n) (tri : 3 ∣ n) (bad : f n ≠ value u v n) :
    f (n-2*t) ≠ value u v (n-2*t) ∧ ¬2 ∣ n-2*t ∧ 3 ∣ n-2*t := by
  have ⟨_,lt,ou,ov,_⟩ := g
  obtain ⟨p,hp,bp⟩ := back g hf (by omega) bad
  obtain ⟨q,hq,bq⟩ := back g hf (by omega) bp
  have parity : ¬2 ∣ n-p-q := by omega
  have tri' := (odd_bad h g good hf (by omega) parity bq).1
  have sum := forced_sum r hp hq (by omega)
  rw [← sum,← Nat.sub_sub]
  exact ⟨bq,parity,tri'⟩

private theorem align {x y z e : Nat} (sum : z+y=x)
    (mod : (x+16-e%16)%16=y%16) : z%16=e%16 := by omega

private theorem odd_agree (h : Extinct u v L) (g : Split u v) (r : Pair u v s t)
    (good : Good u v) (hf : Follows u v a f) (late : a+bitCost v L+34*v ≤ n)
    (odd : ¬2 ∣ n) : f n = value u v n := by
  apply Classical.byContradiction
  intro bad
  have ot := r.ot
  have ls := r.ls
  have lt := r.lt
  have step (i : Nat) (hi : i ≤ 15) :
      f (n-i*(2*t)) ≠ value u v (n-i*(2*t)) ∧ ¬2 ∣ n-i*(2*t) ∧ 3 ∣ n-i*(2*t) := by
    induction i with
    | zero =>
      have tri := (odd_bad h g good hf (by omega) odd bad).1
      simpa using And.intro bad (And.intro odd tri)
    | succ i ih =>
      obtain ⟨diff,parity,tri⟩ := ih (by omega)
      have size := Nat.mul_le_mul (show i ≤ 14 by omega) (show 2*t ≤ 2*v by omega)
      rw [Nat.succ_mul,← Nat.sub_sub]
      exact back_twice h g r good hf (by omega) parity tri diff
  obtain ⟨i,hi,mod⟩ := reach ((n-s)/2+16-(2*s+8)%16) t ot
  obtain ⟨diff,parity,tri⟩ := step i hi
  have size := Nat.mul_le_mul hi (show 2*t ≤ 2*v by omega)
  have twice : i*(2*t) = 2*(i*t) := Nat.mul_left_comm _ _ _
  have os := r.os
  have place : (n-i*(2*t)-s)/2+i*t = (n-s)/2 := by
    rw [twice]
    omega
  exact diff (stop h g r good hf (by omega) parity tri (align place mod))

/-- A common cost for all pairs of odd steps with distinct residues
modulo three. -/
def cost (v L : Nat) := bitCost v L + 35*v

private theorem pair_agree (h : Extinct u v L) (g : Split u v) (r : Pair u v s t)
    (good : Good u v) (hf : Follows u v a f) (late : a+cost v L ≤ n) :
    f n = value u v n := by
  unfold cost at late
  by_cases odd : ¬2 ∣ n
  · exact odd_agree h g r good hf (by omega) odd
  apply Classical.byContradiction
  intro bad
  obtain ⟨p,hp,err⟩ := back g hf (by omega) bad
  have ⟨_,lt,ou,ov,_⟩ := g
  exact err (odd_agree h g r good hf (by omega) (by omega))

/-- Full-value synchronization, even for arbitrary initial histories. -/
theorem full (h : Extinct u v L) (g : Split u v) (good : Good u v)
    (hf : Follows u v a f) (late : a+cost v L ≤ n) : f n = value u v n := by
  have ⟨_,lt,ou,ov,sep⟩ := g
  by_cases hu : 9 ∣ u
  · have r : Pair u v v u := ⟨.inr ⟨rfl,rfl⟩,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
    exact pair_agree h g r good hf late
  by_cases hv : 9 ∣ v
  · have r : Pair u v u v := ⟨.inl ⟨rfl,rfl⟩,by omega,by omega,by omega,
      by omega,by omega,by omega⟩
    exact pair_agree h g r good hf late
  exact h.full g good hu hv hf (by unfold OddPulse.cost; unfold cost bitCost at late; omega)

theorem bound (g : Split u v) (good : Good u v) (dry : Dry u v L) :
    PaperBound u v (cost v L) := by
  have h := (dry_iff g).mp dry
  refine ⟨by unfold cost; omega,?_⟩
  intro a f f' hf hf' m late _
  exact (full h g good hf.1 late).trans (full h g good hf'.1 late).symm

/-- The four arithmetic tests and an interval with no even zero suffice,
without excluding multiples of nine as subtraction steps. -/
theorem classification (g : Split u v) :
    (∃ c, PaperBound u v c) ↔ Good u v ∧ ∃ L, Dry u v L := by
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨good,ext⟩ := necessary g hc
    exact ⟨good,v+c,(dry_iff g).mpr ext⟩
  rintro ⟨good,L,dry⟩
  exact ⟨_,bound g good dry⟩

end IMark.Long.OddPulse.Nine
