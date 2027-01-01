import IMark.Research.OddOrderNineTrue

/-!
# Pointwise and uniform outcome synchronization are invariant under ×9

On the lifted multiples of 27 the division signals are identical.
Every other residue already has a uniform delay by the lower-layer
argument. The two local transfer bounds are explicit, and allow
arbitrary starting heaps in either game.
-/

namespace IMark.Long.OddOrder.Nine
open Sparse ThirdLayers
variable {u v n a b c : Nat}

private def run (u v a : Nat) (seed : Nat → Nat) (m : Nat) : Nat :=
  if 0<u ∧ u<v ∧ a+v≤m then
    mex (run u v a seed (m-v) :: run u v a seed (m-u) :: divValues u v m)
  else seed m
termination_by m

theorem extend (g : ThirdTail.Cone u v) (a : Nat) (seed : Nat → Nat) :
    ∃ f, Follows u v a f ∧ Legal u v (a+v) f ∧ ∀ n, n<a+v → f n=seed n := by
  have pos := g.pos
  have lt := g.lt
  have ok : Follows u v a (run u v a seed) := by
    intro n l
    rw [run,ite_eq_left ⟨pos,lt,l⟩]
  refine ⟨_,ok,⟨fun n l => ok n (by omega),?_⟩,?_⟩
  · intro n l _
    have mexsize (xs : List Nat) : mex xs ≤ xs.length := by
      have sub : List.range (mex xs) ⊆ xs := fun _ h => mem_of_lt_mex (List.mem_range.mp h)
      simpa using List.nodup_range.length_le_of_subset sub
    rw [ok _ l]
    apply Nat.le_trans (mexsize _)
    simp [moves,IMark.moves,divValues,pos,show 0<v by omega,
      show u≤n by omega,show v≤n by omega]
  intro n l
  rw [run,ite_eq_right (by omega)]

/-- Delay when passing from the smaller game to the larger one. -/
def upCost (u v c : Nat) := start (9*u) (9*v) 3 + 4*(9*v) + 9*(1+v+c)

/-- Delay when passing from the larger game to the smaller one. -/
def downCost (u v c : Nat) := start u v 1 + 4*v + v + c/9 + 1

theorem up (g : ThirdTail.Cone u v) (h : LocalBound u v (a/9+1+v) c) :
    LocalBound (9*u) (9*v) a (upCost u v c) := by
  intro f f' hf hf' n l
  unfold upCost at l
  by_cases d : 27 ∣ n
  · obtain ⟨t,rfl⟩ := d
    obtain ⟨p,fp,lp,sp⟩ := extend g (a/9+1) (fun i => f (9*i))
    obtain ⟨q,fq,lq,sq⟩ := extend g (a/9+1) (fun i => f' (9*i))
    have eq := h p q lp lq (3*t) (by omega)
    rw [show 27*t=9*(3*t) by omega]
    exact (trace g fp hf.1 (by omega) (fun m hm _ => by rw [sp m hm])
      (Nat.dvd_mul_right 3 t)).trans (eq.trans (trace g fq hf'.1 (by omega)
        (fun m hm _ => by rw [sq m hm]) (Nat.dvd_mul_right 3 t)).symm)
  have du : 3^(2+1) ∣ 9*u := Nat.mul_dvd_mul_left 9 g.left
  have dv : 3^(2+1) ∣ 9*v := Nat.mul_dvd_mul_left 9 g.right
  have late : a+start (9*u) (9*v) 3+4*(9*v)≤n := by omega
  rw [outside (same (larger g)) du dv hf.1 d late,
    outside (same (larger g)) du dv hf'.1 d late]

theorem down (g : ThirdTail.Cone u v) (h : LocalBound (9*u) (9*v) (9*a+9*v) c) :
    LocalBound u v a (downCost u v c) := by
  intro f f' hf hf' n l
  unfold downCost at l
  by_cases d : 3 ∣ n
  · obtain ⟨p,fp,lp,sp⟩ := extend (larger g) (9*a) (fun i => f (i/9))
    obtain ⟨q,fq,lq,sq⟩ := extend (larger g) (9*a) (fun i => f' (i/9))
    have eq := h p q lp lq (9*n) (by omega)
    have a := trace g hf.1 fp (Nat.le_refl _)
      (fun m hm _ => by rw [sp (9*m) (by omega),Nat.mul_div_cancel_left _ (by decide : 0<9)]) d
    have b := trace g hf'.1 fq (Nat.le_refl _)
      (fun m hm _ => by rw [sq (9*m) (by omega),Nat.mul_div_cancel_left _ (by decide : 0<9)]) d
    exact a.symm.trans (eq.trans b)
  have late : a+start u v 1+4*v≤n := by omega
  rw [outside (k:=0) (same g) g.left g.right hf.1 d late,
    outside (k:=0) (same g) g.left g.right hf'.1 d late]

theorem point (g : ThirdTail.Cone u v) : Point (9*u) (9*v) ↔ Point u v := by
  constructor
  · intro p a
    obtain ⟨c,h⟩ := p (9*a+9*v)
    exact ⟨_,down g h⟩
  intro p a
  obtain ⟨c,h⟩ := p (a/9+1+v)
  exact ⟨_,up g h⟩

theorem uniform (g : ThirdTail.Cone u v) : Uniform (9*u) (9*v) ↔ Uniform u v := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_,fun _ => down g (h _)⟩
  rintro ⟨c,h⟩
  exact ⟨_,fun _ => up g (h _)⟩

/-- Iteration is valid also when the orders at three differ. -/
theorem powers (g : ThirdTail.Cone u v) (k : Nat) :
    (∀ n, value (9^k*u) (9^k*v) (9^k*n)=0 ↔ value u v n=0) ∧
    (Point (9^k*u) (9^k*v) ↔ Point u v) ∧
    (Uniform (9^k*u) (9^k*v) ↔ Uniform u v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have shape : ThirdTail.Cone (9^k*u) (9^k*v) := by
      rw [show 9=3^2 by rfl,← Nat.pow_mul]
      exact Cone.larger g _
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc]
    refine ⟨?_,(point shape).trans ih.2.1,(uniform shape).trans ih.2.2⟩
    intro n
    rw [Nat.mul_assoc,outcome shape,ih.1]

end IMark.Long.OddOrder.Nine
