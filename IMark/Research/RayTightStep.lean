import IMark.Research.Transfer14FrontFixed

/-!
# A one-sided shift in the scored transition

A valid position can be increased by at most 540 before the local or
fixed-clock certificate supplies a step. Keeping this shift separate
from the symmetric error makes the price of a step depend on both
its scale and the old power of two.
-/

namespace IMark.Long.Front.Config

variable {g : Config}

private theorem next_shift (jump : g.Jump) (fixed : g.Fixed) (x i : Nat)
    (hx : 54000 ≤ x) (hi : g.Valid x i) :
    ∃ d, d ≤ 18 ∧ g.Next (x+30*d) i 2000000 := by
  apply Classical.byContradiction
  intro no
  have along (j : Nat) (hj : j ≤ 19) : g.Valid (x+30*j) i := by
    induction j with
    | zero => simpa using hi
    | succ j ih =>
      have h₀ := ih (by omega)
      have h₁ := (jump _ _ (by omega) h₀).resolve_right
        (fun he => no ⟨j,by omega,he⟩)
      refine ⟨by rwa [Nat.mul_succ,← Nat.add_assoc],hi.2.1,?_⟩
      rw [show (x+30*(j+1))%30 = x%30 by omega]
      exact hi.2.2
  let d := 18 - (((x+2)/5 - 1)/6)%18
  have hd : 1 ≤ d ∧ d ≤ 18 := by unfold d; omega
  apply no
  refine ⟨d,hd.2,fixed _ _ (by omega) (along d (by omega)) ?_ ?_ ?_⟩
  · rw [show x+30*d-30 = x+30*(d-1) by omega]
    exact (along (d-1) (by omega)).1
  · rw [show x+30*d+30 = x+30*(d+1) by omega]
    exact (along (d+1) (by omega)).1
  · unfold d
    omega

/-- The backward inequality incurs no error from the shift.
The forward inequality pays for it at the actual scale of the step. -/
theorem scaled_step (jump : g.Jump) (fixed : g.Fixed) (x i : Nat)
    (hx : 54000 ≤ x) (hi : g.Valid x i) :
    ∃ y v w, g.Valid y v ∧ w ≤ 6 ∧
      g.score v (y%30)+25 ≤ g.score i (x%30)+8*w ∧
      27*(2^v*y) ≤ 3^w*(2^i*x)+2000000+3^w*(2^i*540) ∧
      3^w*(2^i*x) ≤ 27*(2^v*y)+2000000 := by
  obtain ⟨d,hd,y,v,w,hy,hw,hs,hl,hr⟩ := next_shift jump fixed x i hx hi
  rw [show (x+30*d)%30 = x%30 by omega] at hs
  have h := Nat.mul_le_mul_left (3^w)
    (Nat.mul_le_mul_left (2^i) (show 30*d ≤ 540 by omega))
  rw [Nat.mul_add (2^i),Nat.mul_add (3^w)] at hl hr
  exact ⟨y,v,w,hy,hw,hs,by omega,by omega⟩

/-- Two functions on the score suffice. `floor` keeps every future step
inside the domain of the local certificate. `error` bounds the total
displacement in units of the current weighted position. -/
structure Ledger (g : Config) where
  floor : Nat → Nat
  error : Nat → Nat
  guard : ∀ i r, i ≤ 7 → r < 30 → g.score i r ≤ 72 →
    2^i*54000 ≤ floor (g.score i r)
  pay : ∀ i r s w, i ≤ 7 → r < 30 → g.score i r ≤ 72 → s ≤ 72 → w ≤ 6 →
    s+25 ≤ g.score i r + 8*w →
    27*floor s+2000000 ≤ 3^w*floor (g.score i r) ∧
    27*error s+2000000+3^w*(2^i*540) ≤ 3^w*error (g.score i r)

end IMark.Long.Front.Config
