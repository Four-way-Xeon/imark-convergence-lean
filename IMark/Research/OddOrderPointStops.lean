import IMark.Research.OddOrderPointOrbit

/-!
# Stopping the two kinds of numerical error without coprimality

An odd progression either reaches a zero, or its two subtraction
inputs are eventually both true zeros. On an even central progression
the same alternative concerns the three possible predecessors after
two subtractions. The central one of the three is six times an
even unit, chosen to avoid a factor of three.
-/

namespace IMark.Long.OddOrder.Repeats
variable {A x y j B h n r N : Nat} (b : Repeats A x y j B h)
include b

theorem odd : OddStop A x y := by
  intro n row
  by_cases good : ∃ i, Z A x y (n+i*(x+y))
  · obtain ⟨i,z⟩ := good
    exact ⟨i,.inl z⟩
  have := b.pair.facts
  have low := b.miss row (fun i z => good ⟨i,z⟩)
  obtain ⟨M,all⟩ := b.units
  let i := M+y
  have l := Nat.le_mul_of_pos_right i (show 0<x+y by omega)
  have d := b.pair.progress i
  have e : (n+i*(x+y))%h=n%h := by rw [b.sum,← Nat.mul_assoc,Nat.add_mul_mod_self_right]
  have p := (tail_congr e).mpr low
  have big : M+y ≤ n+i*(x+y) := by unfold i at *;omega
  exact ⟨i,.inr ⟨all _ (by omega) (by omega) (by omega)
    (b.retreat (.inl rfl) (by omega) p),all _ (by omega) (by omega) (by omega)
    (b.retreat (.inr rfl) (by omega) p)⟩⟩

private theorem lower (l : B+2*y ≤ n) (row : n%12=6)
    (fail : ¬∃ i, Z A x y (n+i*(2*(x+y)))) : Tail A x y h n False := by
  have := b.pair.facts
  have := b.sum
  have := b.unit
  obtain ⟨i,r,t,e⟩ := b.pair.align (by omega) (n/2) (by omega)
  have eq : n+2*i*(x+y)=6*r := by rw [Nat.mul_assoc]; omega
  have low : Tail A x y h r False := by
    apply b.miss t
    intro k z
    have := b.pair.progress k
    apply fail
    refine ⟨i+3*k,?_⟩
    rw [show n+(i+3*k)*(2*(x+y))=6*(r+k*(x+y)) by
      rw [Nat.mul_left_comm (i+3*k) 2,Nat.add_mul,Nat.mul_assoc 3,Nat.mul_add 6];omega]
    exact b.pair.six_zero b.prior (by omega) (by omega) z
  have e' : (6*r)%h=n%h := by rw [←eq,b.sum,← Nat.mul_assoc (2*i) 6 h,Nat.add_mul_mod_self_right]
  exact (tail_congr e').mp (b.scale.mpr low)

private theorem choose (l : B+2*y ≤ n) (row : n%12=6) (M : Nat) :
    ∃ i t, M+B+2*y ≤ t ∧ 2 ∣ t ∧ ¬3 ∣ t ∧ n+i*(2*(x+y))=6*t+(x+y) := by
  have := b.pair.facts
  have m := b.sum
  have u := b.unit
  have pos : 0<h := by omega
  let k := M+B+2*y
  let t := (n-(x+y))/6+2*(k*h)
  have size : M+B+2*y ≤ t := by
    have v := Nat.le_mul_of_pos_right k pos
    unfold t k at *
    omega
  have even : 2 ∣ t := by unfold t;omega
  have e : n+k*(2*(x+y))=6*t+(x+y) := by
    unfold t
    rw [m,Nat.mul_left_comm k 2,Nat.mul_left_comm k 6]
    omega
  by_cases d : 3 ∣ t
  · exact ⟨k+1,t+2*h,by omega,by omega,by omega,by rw [Nat.succ_mul];omega⟩
  exact ⟨k,t,size,even,d,e⟩

theorem even : EvenStop A x y B := by
  intro n l row
  by_cases good : ∃ i, Z A x y (n+i*(2*(x+y)))
  · obtain ⟨i,z⟩ := good
    exact ⟨i,.inl z⟩
  have := b.pair.facts
  have low := b.lower l row good
  obtain ⟨M,all⟩ := b.units
  obtain ⟨i,t,lt,et,ut,eq⟩ := b.choose l row M
  let q := n+i*(2*(x+y))
  have e : q=6*t+(x+y) := eq
  have res : q%h=n%h := by
    unfold q
    rw [b.sum,← Nat.mul_assoc 2 6,← Nat.mul_assoc i (2*6),Nat.add_mul_mod_self_right]
  have lp : Tail A x y h q False := (tail_congr res).mpr low
  have stop (p : Nat) (choice : p=x ∨ p=y) : Z A x y (q-2*p) := by
    have hit := b.retreat choice (by omega) (b.retreat choice (by omega) lp)
    rw [show q-2*p=q-p-p by omega]
    exact all _ (by omega) (by omega) (by omega) hit
  have centre : Z A x y (q-(x+y)) := by
    have hit := b.retreat (.inr rfl) (by omega) (b.retreat (.inl rfl) (by omega) lp)
    rw [show q-x-y=6*t by omega] at hit
    have z := all _ (by omega) et ut (b.scale.mp hit)
    rw [show q-(x+y)=6*t by omega]
    exact b.pair.six_zero b.prior (by omega) (by omega) z
  exact ⟨i,.inr ⟨stop _ (.inl rfl),centre,stop _ (.inr rfl)⟩⟩

end IMark.Long.OddOrder.Repeats
