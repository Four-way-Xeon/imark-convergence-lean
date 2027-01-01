import IMark.Research.WaitSlopeOrder

/-!
# Global linear bounds by erasing loops

If r = p/q is an upper candidate, the increment of q*y - p*x
across every short prefix loop is nonpositive. Appending a suffix
multiplies this increment by a power of the base. Thus deleting
such a loop cannot worsen the bound. The reverse comparison yields
the lower endpoint. We keep both calculations in the naturals.
-/

namespace IMark.Driven.Joint.Slope

variable {b : Nat} {Q : Type} {F : Nat → Nat} {r : Rate} {hi : Bool}
  {B C x y dx dy : Nat} {u v t : Word b}

def Fits (hi : Bool) (r : Rate) (B x y : Nat) : Prop :=
  if hi then r.2*y ≤ r.1*x+B else r.1*x ≤ r.2*y+B

theorem Fits.weaken (h : Fits hi r B x y) (le : B ≤ C) : Fits hi r C x y := by
  cases hi with
  | true => exact Nat.le_trans h (Nat.add_le_add_left le _)
  | false => exact Nat.le_trans h (Nat.add_le_add_left le _)

theorem Fits.add (h : Fits hi r B x y) (g : Beats hi r (dy,dx)) (k : Nat) :
    Fits hi r B (x+k*dx) (y+k*dy) := by
  cases hi with
  | true =>
    change r.2*y ≤ r.1*x+B at h
    change r.2*dy ≤ r.1*dx at g
    change r.2*(y+k*dy) ≤ r.1*(x+k*dx)+B
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm r.2 k,Nat.mul_left_comm r.1 k]
    have := Nat.mul_le_mul_left k g
    omega
  | false =>
    change r.1*x ≤ r.2*y+B at h
    change r.1*dx ≤ r.2*dy at g
    change r.1*(x+k*dx) ≤ r.2*(y+k*dy)+B
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_left_comm r.1 k,Nat.mul_left_comm r.2 k]
    have := Nat.mul_le_mul_left k g
    omega

theorem Fits.insert (hb : 0 < b) (h : Fits hi r B (fst (u++t)) (snd (u++t)))
    (g : Beats hi r (rate u v)) : Fits hi r B (fst ((u++v)++t)) (snd ((u++v)++t)) := by
  rw [fst_increment hb,snd_increment hb]
  exact h.add g _

theorem Fits.short (hi : Bool) (r : Rate) (hb : 0 < b) (w : Word b) :
    Fits hi r ((r.1+r.2)*b^w.length) (fst w) (snd w) := by
  have hx := Nat.mul_le_mul_left r.1 (Nat.le_of_lt (fst_lt hb w))
  have hy := Nat.mul_le_mul_left r.2 (Nat.le_of_lt (snd_lt hb w))
  rw [Nat.add_mul]
  cases hi <;> simp only [Fits,ite_true,Bool.false_eq_true,ite_false] <;> omega

variable (A : Reader b Q)

/-- A zero change of input on a removable loop forces zero change
of output. This is exactly where single-valuedness is used. -/
theorem invisible (hb : 0 < b) (read : A.Reads (fun a c => F a=c))
    (lp : A.run A.initial (u++v)=A.run A.initial u)
    (acc : A.accept (A.run A.initial (u++t))=true)
    (eq : fst (u++v)=fst u) : snd (u++v)=snd u := by
  have full : A.accept (A.run A.initial ((u++v)++t))=true := by
    rwa [A.skip _ _ _ _ lp]
  have h := (read _).mp full
  rw [fst_append (u++v),eq,← fst_append,(read _).mp acc,
    snd_append u t,snd_append (u++v)] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hb) (Nat.add_right_cancel h.symm)

/-- One comparison suffices for a loop with *any* accepting suffix. -/
theorem loop_comparison [DecidableEq Q] (hb : 0 < b)
    (read : A.Reads (fun a c => F a=c)) (best : ∀ s ∈ rates A, Beats hi r s)
    (le : (u++v).length ≤ A.states.length) (lp : A.run A.initial (u++v)=A.run A.initial u)
    (acc : A.accept (A.run A.initial (u++t))=true) : Beats hi r (rate u v) := by
  by_cases pos : fst u < fst (u++v)
  · exact best _ ((mem_rates A _).mpr ⟨u,v,⟨le,lp,pos,t,acc⟩,rfl⟩)
  have x := Nat.le_antisymm (Nat.le_of_not_gt pos) (fst_mono hb u v)
  have y := invisible A hb read lp acc x
  simp [rate,Beats,x,y]

/-- The same explicit error budget will work in both directions. -/
def budget (r : Rate) := (r.1+r.2)*b^(A.states.length-1)

theorem bound_word [DecidableEq Q] (hb : 0 < b) (read : A.Reads (fun a c => F a=c))
    (best : ∀ s ∈ rates A, Beats hi r s) (w : Word b)
    (acc : A.accept (A.run A.initial w)=true) :
    Fits hi r (budget A r) (fst w) (snd w) := by
  by_cases short : w.length < A.states.length
  · exact (Fits.short hi r hb w).weaken
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (by omega : w.length ≤ A.states.length-1)))
  obtain ⟨u,v,t,e,hv,le,lp⟩ := A.cut A.initial w (by omega)
  rw [e,A.skip _ _ _ _ lp] at acc
  have small := bound_word hb read best (u++t) acc
  rw [e]
  exact small.insert hb (loop_comparison A hb read best le lp acc)
termination_by w.length
decreasing_by rw [e]; simp only [List.length_append]; omega

theorem bound [DecidableEq Q] (hb : 1 < b) (read : A.Reads (fun a c => F a=c))
    (best : ∀ s ∈ rates A, Beats hi r s) (a : Nat) : Fits hi r (budget A r) a (F a) := by
  obtain ⟨w,x,y⟩ := pair_word hb a (F a)
  have acc := (read w).mpr (by rw [x,y])
  have h := bound_word A (by omega) read best w acc
  rwa [x,y] at h

end IMark.Driven.Joint.Slope
