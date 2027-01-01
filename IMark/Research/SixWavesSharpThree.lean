import IMark.Research.SixWavesSharpWindows

/-!
# A late restart near cell 3z

A local blocker makes the five cells from 3z+12 independent
of all initial values, even for starts well past cell 2z.
-/

namespace IMark.Long.SixWaves.Sharp
local notation "G" => value 3 15
variable {w z x a : Nat} {f : Nat → Nat}

private theorem around_three (p : Band w) (e : z = 6*w) (d : 16 ∣ z)
    (xe : x = 3*z+12) (early : a+63 ≤ 3*x) (hf : Follows 3 15 a f) :
    f (3*(x-2)) = 0 ∧ f (3*x) = 0 ∧ f (3*(x+1)) = 1 ∧
    f (3*(x+2)) = 0 ∧ f (3*(x+4)) = 0 := by
  have h : Band z := e.symm ▸ p.grow
  have := p.large
  have := p.mult
  have block : G (x-3) = 0 := by
    have hit := h.high ((x-3)/3) (by omega) (by omega) (by omega)
    unfold Z at hit
    rwa [show 3*((x-3)/3)=x-3 by omega] at hit
  have stop := avoid_zero hf (by omega) block
  have l : f (3*(x-2)) = 0 :=
    zero hf (by omega) (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
      (by rwa [show x-2-1=x-3 by omega]) (unit_even (by omega) (by omega))
      (no_odd (by omega) (by omega))
  have c : f (3*x) = 0 :=
    middle_zero hf (by omega) (by omega)
      (inner h (by omega) (by omega) (by omega))
      (avoid_third (by omega) (by omega) (p.middle (by omega) (by omega) (by omega) (by omega)))
  have o : f (3*(x+1)) = 1 :=
    one hf (by omega) (by omega) (unit_odd (by omega) (by omega))
      (avoid_one hf (by omega) (by omega) (by omega) (.inr (by omega)))
      (by rw [show x+1-1=x by omega,c]; decide)
  have r : f (3*(x+2)) = 0 :=
    zero hf (by omega) (by rwa [show x+2-5=x-3 by omega])
      (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
      (unit_even (by omega) (by omega)) (no_odd (by omega) (by omega))
  have v : f (3*(x+4)) = 0 :=
    zero hf (by omega) (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
      (fun z => ((scaled_update hf (by omega)).mp z).1 r)
      (unit_even (by omega) (by omega)) (inner h (by omega) (by omega) (by omega))
  exact ⟨l,c,o,r,v⟩

theorem three (p : Band w) (e : z = 6*w) (d : 16 ∣ z)
    (early : a+27 ≤ 9*z) : Done a (9*z+36) := by
  let x := 3*z+12
  have xe : x = 3*z+12 := rfl
  have q := fun (f : Nat → Nat) (hf : Follows 3 15 a f) =>
    around_three p e d xe (by omega) hf
  have l : Fixed a (x-2) := fixed 0 fun g hg => (q g hg).1
  have c : Fixed a x := fixed 0 fun g hg => (q g hg).2.1
  have o : Fixed a (x+1) := fixed 1 fun g hg => (q g hg).2.2.1
  have r : Fixed a (x+2) := fixed 0 fun g hg => (q g hg).2.2.2.1
  have k : Fixed a (x+3) := next (by omega) (by rwa [show x+3-5=x-2 by omega]) r
  have v : Fixed a (x+4) := fixed 0 fun g hg => (q g hg).2.2.2.2
  apply finish (b := x) (by omega) (by omega)
  intro n ll rr
  rcases (show n=x ∨ n=x+1 ∨ n=x+2 ∨ n=x+3 ∨ n=x+4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact c
  · exact o
  · exact r
  · exact k
  exact v

end IMark.Long.SixWaves.Sharp
