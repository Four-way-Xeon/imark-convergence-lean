import IMark.Research.CrossSamples
import IMark.Research.TernarySamples23
import IMark.Research.Transfer14Tail

/-!
# Opposite missing zeros are separated on the failure branch

At block n we inspect heaps 5*n+u and 5*n+v. A nonzero at the
first and a nonzero at the second have different underlying centres
on the conditional ternary rays, even across different blocks.
The two centres cannot coincide, by parity for the first game and
by the prohibition on adjacent doubling levels for the second.
A finite bound on the ray seeds then gives a relative separation.
-/

namespace IMark.Long.Cross

open Rank

variable {u v b m n M x y : Nat}

/-- Natural-number distance of block indices. -/
def gap (m n : Nat) := (m-n)+(n-m)

private def Ray (M x : Nat) := ∃ r k : Nat, r ≤ M ∧ x = r*3^k

private theorem Ray.times {d : Nat} (h : Ray M x) (hd : d ≤ 8) :
    Ray (8*M) (d*x) := by
  obtain ⟨r,k,hr,rfl⟩ := h
  exact ⟨d*r,k,Nat.mul_le_mul hd hr,(Nat.mul_assoc d r _).symm⟩

private theorem multiple_gap {d : Nat} (hx : d ∣ x) (hy : d ∣ y) (ne : x ≠ y) :
    d ≤ gap x y :=
  Nat.le_of_dvd (by unfold gap; omega) (Nat.dvd_add (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx))

private theorem separation (hx : Ray M x) (hy : Ray M y) (ne : x ≠ y) :
    x+y ≤ (2*M+1)*gap x y := by
  obtain ⟨r,i,hr,ex⟩ := hx
  obtain ⟨s,j,hs,ey⟩ := hy
  have atX : 3^i ∣ x := ⟨r,ex.trans (Nat.mul_comm _ _)⟩
  have atY : 3^j ∣ y := ⟨s,ey.trans (Nat.mul_comm _ _)⟩
  rw [Nat.succ_mul,Nat.mul_assoc]
  rcases Nat.le_total i j with h|h
  · have le := multiple_gap atX (Nat.dvd_trans (Nat.pow_dvd_pow _ h) atY) ne
    have := Nat.mul_le_mul hr le
    unfold gap at *
    omega
  have le := multiple_gap (Nat.dvd_trans (Nat.pow_dvd_pow _ h) atX) atY ne
  have := Nat.mul_le_mul hs le
  unfold gap at *
  omega

private theorem buffered (hx : Ray M x) (hy : Ray M y) (ne : x ≠ y)
    (hm : gap m x ≤ 6) (hn : gap n y ≤ 6) (big : 12*(2*M+1)+12 ≤ m)
    (big' : 12*(2*M+1)+12 ≤ n) :
    m+n ≤ 2*(2*M+1)*gap m n := by
  have bound : gap x y ≤ gap m n+12 := by unfold gap at *; omega
  have cost := Nat.le_trans (separation hx hy ne) (Nat.mul_le_mul_left (2*M+1) bound)
  rw [Nat.mul_add,Nat.mul_comm _ 12] at cost
  have distance : m+n ≤ x+y+12 := by unfold gap at *; omega
  rw [Nat.mul_assoc]
  omega

namespace First
open Phase14.Tail

private theorem ray (h : Law b) (hn : b ≤ n) (e : event n) : Cross.Ray (3*b) n := by
  obtain ⟨r,k,_,hr,_,eq⟩ := (h.ray hn).mp e
  exact ⟨r,k,by omega,eq⟩

theorem apart (h : Law b) (hm : 576*b+24 ≤ m) (hn : 576*b+24 ≤ n)
    (a : value 1 4 (5*m+1) ≠ 0) (c : value 1 4 (5*n+4) ≠ 0) :
    m+n ≤ (96*b+2)*gap m n := by
  have am : doubled m := Classical.byContradiction fun no =>
    a ((h.right_rule m (by omega)).mpr no)
  have cn : event (n+1) ∨ event (n+2) := by
    apply Classical.or_iff_not_imp_left.mpr
    intro off
    apply Classical.byContradiction
    intro miss
    have z := (h.left_rule (n+1) (by omega)).mpr ⟨off,miss⟩
    apply c
    unfold left at z
    rwa [show 5*(n+1)-1 = 5*n+4 by omega] at z
  obtain ⟨x,hx,ex,near⟩ : ∃ x, b ≤ x ∧ event x ∧ gap n x ≤ 6 := by
    rcases cn with e|e
    · exact ⟨n+1,by omega,e,by unfold gap; omega⟩
    exact ⟨n+2,by omega,e,by unfold gap; omega⟩
  obtain ⟨div,ev⟩ := am
  have odd := h.odd _ hx ex
  have z := buffered ((ray h (by omega) ev).times (by decide : 2 ≤ 8))
    ((ray h hx ex).times (by decide : 1 ≤ 8)) (by omega)
    (by unfold gap; omega : gap m _ ≤ 6) (by simpa using near) (by omega) (by omega)
  rwa [show 2*(2*(8*(3*b))+1) = 96*b+2 by omega] at z

end First

namespace Second
open Waves23 Rays

private theorem left (h : Law b) (hn : 2*b ≤ n) (hl : L (5*n)) :
    ∃ e, b ≤ e ∧ event e ∧ 2*e ≤ n ∧ n ≤ 2*e+1 := by
  refine ⟨n/2,by omega,?_,by omega,by omega⟩
  by_cases he : 2 ∣ n
  · unfold event
    rwa [show 10*(n/2) = 5*n by omega]
  exact ((h.odd _ (by omega)).mp (by rwa [show 10*(n/2)+5=5*n by omega])).1

private theorem right (h : Law b) (hn : 4*b ≤ n) (hr : R (5*n)) :
    ∃ e, b ≤ e ∧ event e ∧ 4*e ≤ n ∧ n ≤ 4*e+2 := by
  obtain ⟨hd,hl⟩ := (h.right n (by omega)).mp hr
  obtain ⟨e,he,hit,lo,hi⟩ := left h (by omega) hl
  exact ⟨e,he,hit,by omega,by omega⟩

private theorem triple (h : Law b) (hn : b ≤ n) (e : event n) : event (3*n) :=
  (h.even _ (by omega)).mpr ⟨Nat.dvd_mul_right _ _,
    by rwa [Nat.mul_div_cancel_left n (by decide : 0 < 3)]⟩

private theorem two (h : Law b) (hm : 12*b ≤ m) (a : value 2 3 (5*m+2) ≠ 0) :
    ∃ e, b ≤ e ∧ event e ∧ (gap m (2*e) ≤ 6 ∨ gap m (8*e) ≤ 6) := by
  by_cases p : L (5*m)
  · obtain ⟨e,he,z,lo,hi⟩ := left h (by omega) p
    exact ⟨e,he,z,.inl (by unfold gap; omega)⟩
  by_cases q : 2 ∣ m ∧ R (5*(m/2))
  · obtain ⟨e,he,z,lo,hi⟩ := right h (by omega) q.2
    exact ⟨e,he,z,.inr (by have := q.1; unfold gap; omega)⟩
  have r : m%3=2 ∧ L (5*((m+1)/3)) := by
    apply Classical.byContradiction
    intro no
    exact a ((h.two _ (by omega)).mpr
      ⟨p,fun x y => q ⟨x,y⟩,fun x y => no ⟨x,y⟩⟩)
  obtain ⟨e,he,z,lo,hi⟩ := left h (by omega) r.2
  exact ⟨3*e,by omega,triple h he z,.inl (by have := r.1; unfold gap; omega)⟩

private theorem three (h : Law b) (hn : 12*b ≤ n) (c : value 2 3 (5*n+3) ≠ 0) :
    ∃ e, b ≤ e ∧ event e ∧ gap n (4*e) ≤ 6 := by
  by_cases p : R (5*n)
  · obtain ⟨e,he,z,lo,hi⟩ := right h (by omega) p
    exact ⟨e,he,z,by unfold gap; omega⟩
  by_cases q : ¬ 2 ∣ n ∧ L (5*((n+1)/2))
  · obtain ⟨e,he,z,lo,hi⟩ := left h (by omega) q.2
    exact ⟨e,he,z,by have := q.1; unfold gap; omega⟩
  have r : 3 ∣ n ∧ R (5*(n/3)) := by
    apply Classical.byContradiction
    intro no
    exact c ((h.three _ (by omega)).mpr
      ⟨p,fun x y => q ⟨x,y⟩,fun x y => no ⟨x,y⟩⟩)
  obtain ⟨e,he,z,lo,hi⟩ := right h (by omega) r.2
  exact ⟨3*e,by omega,triple h he z,by have := r.1; unfold gap; omega⟩

private theorem ray (h : Law b) (hn : b ≤ n) (e : event n) : Cross.Ray (3*b) n := by
  obtain ⟨r,k,_,hr,_,eq⟩ := (h.ray hn).mp e
  exact ⟨r,k,by omega,eq⟩

theorem apart (h : Law b) (hm : 576*b+24 ≤ m) (hn : 576*b+24 ≤ n)
    (a : value 2 3 (5*m+2) ≠ 0) (c : value 2 3 (5*n+3) ≠ 0) :
    m+n ≤ (96*b+2)*gap m n := by
  obtain ⟨e,he,ev,e₂|e₈⟩ := two h (by omega) a
  all_goals
    obtain ⟨f,hf,fv,f₄⟩ := three h (by omega) c
    have ne : 2*e ≠ 4*f ∧ 8*e ≠ 4*f := by
      constructor
      · intro eq
        exact TernarySamples23.separate h hf fv (by rwa [show 2*f=e by omega])
      intro eq
      exact TernarySamples23.separate h he ev (by rwa [show 2*e=f by omega])
    rw [show 96*b+2 = 2*(2*(8*(3*b))+1) by omega]
  · exact buffered ((ray h he ev).times (by decide : 2 ≤ 8))
      ((ray h hf fv).times (by decide : 4 ≤ 8)) ne.1 e₂ f₄ (by omega) (by omega)
  exact buffered ((ray h he ev).times (by decide : 8 ≤ 8))
    ((ray h hf fv).times (by decide : 4 ≤ 8)) ne.2 e₈ f₄ (by omega) (by omega)

end Second

/-- The two sets of exceptional winning indices have a fixed relative
gap if pointwise convergence fails. The constant can depend on the tail. -/
theorem relative_gap (g : Star u v) (fail : ¬ Pointwise u v) :
    ∃ C, 0 < C ∧ ∀ m n, 6*C+12 ≤ m → 6*C+12 ≤ n →
      value u v (5*m+u) ≠ 0 → value u v (5*n+v) ≠ 0 → m+n ≤ C*gap m n := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨b,h⟩ := Phase14.Tail.failure_iff.mp fail
    exact ⟨96*b+2,by omega,fun _ _ hm hn => First.apart h (by omega) (by omega)⟩
  obtain ⟨b,h⟩ := Phase23.failure_iff_rays.mp fail
  exact ⟨96*b+2,by omega,fun _ _ hm hn => Second.apart h (by omega) (by omega)⟩

end IMark.Long.Cross
