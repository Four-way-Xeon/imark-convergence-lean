import IMark.Research.SixWavesSharpTwo

/-!
# Exact right endpoint

The five consecutive cells from 12z-9 through 12z-5 always read
1,0,1,3,1 after arbitrary sufficiently early initials. The adjacent
heap at 36z-30 will be the lower-bound witness.
-/

namespace IMark.Long.SixWaves.Sharp
local notation "G" => value 3 15
variable {a z w : Nat} {f : Nat → Nat}

private theorem three (x : Nat) : mex [mex [x,0,0],1,0,2] = 3 := by
  have h : mex [x,0,0] < 3 := by
    apply Classical.byContradiction
    intro fail
    have l : 1 ∈ [x,0,0] := mem_of_lt_mex (by omega)
    have r : 2 ∈ [x,0,0] := mem_of_lt_mex (by omega)
    simp at l r
    omega
  rcases (show mex [x,0,0] = 0 ∨ mex [x,0,0] = 1 ∨ mex [x,0,0] = 2 by omega)
    with e|e|e <;> rw [e] <;> decide

private theorem guard (h : Band z) (early : a+87 ≤ 36*z) (hf : Follows 3 15 a f) :
    f (3*(12*z-12)) = 0 ∧ f (3*(12*z-9)) = 1 ∧
    f (3*(12*z-8)) = 0 ∧ f (3*(12*z-7)) = 1 := by
  have := h.large
  have := h.mult
  have t : G (12*z-9) = 0 := by
    have u := h.after
    unfold Z at u
    rwa [show 3*(4*z-3)=12*z-9 by omega] at u
  have c : f (3*(12*z-12)) = 0 :=
    middle_zero hf (by omega) (by omega)
      (no_double (by omega) (by omega) (h.middle (by omega) (by omega) (by omega) (by omega)))
      (avoid_third (by omega) (by omega) (h.middle (by omega) (by omega) (by omega) (by omega)))
  have l : f (3*(12*z-9)) = 1 :=
    one hf (by omega) (by omega) t
      (avoid_one hf (by omega) (by omega) (by omega) (.inl (by omega)))
      (avoid_one hf (by omega) (by omega) (by omega) (.inl (by omega)))
  have r : f (3*(12*z-8)) = 0 := by
    refine zero hf (by omega) (avoid_zero hf (by omega) (unit_odd (by omega) (by omega)))
      ?_ (unit_even (by omega) (by omega)) ?_
    · rw [show 12*z-8-1=12*z-9 by omega,l]
      decide
    intro hit
    have u := ((even_unit (by omega) (by omega) (by omega)).mp hit).2.1
    exact u (h.rise (by omega) (by omega) (by omega))
  have q : f (3*(12*z-7)) = 1 :=
    one hf (by omega) (by omega) (unit_odd (by omega) (by omega))
      (by rw [show 12*z-7-5=12*z-12 by omega,c]; decide)
      (by rw [show 12*z-7-1=12*z-8 by omega,r]; decide)
  exact ⟨c,l,r,q⟩

private theorem end_frame (p : Band w) (e : z = 6*w) (early : a+87 ≤ 36*z)
    (hf : Follows 3 15 a f) :
    f (3*(12*z-9)) = 1 ∧ f (3*(12*z-8)) = 0 ∧ f (3*(12*z-7)) = 1 ∧
    f (3*(12*z-6)) = 3 ∧ f (3*(12*z-5)) = 1 := by
  have h : Band z := e.symm ▸ p.grow
  have := h.large
  have := h.mult
  obtain ⟨c,l,r,q⟩ := guard h early hf
  have d : f (3*(12*z-6)) = 3 := by
    have half : Z ((12*z-6)/2) := h.rise (by omega) (by omega) (by omega)
    unfold Z at half
    rw [even_rule hf (by omega) (by omega),half,two p e,
      show 12*z-6-1=12*z-7 by omega,q,show 12*z-6-5=12*z-11 by omega,
      odd_rule hf (by omega) (by omega),show 12*z-11-1=12*z-12 by omega,c,
      unit_odd (n := 12*z-11) (by omega) (by omega)]
    exact three _
  have y : f (3*(12*z-5)) = 1 :=
    one hf (by omega) (by omega) (unit_odd (by omega) (by omega))
      (avoid_one hf (by omega) (by omega) (by omega) (.inl (by omega)))
      (by rw [show 12*z-5-1=12*z-6 by omega,d]; decide)
  exact ⟨l,r,q,d,y⟩

theorem twelve (p : Band w) (e : z = 6*w) (early : a+92 ≤ 36*z) :
    Done a (36*z-29) := by
  have := p.large
  have q := fun (g : Nat → Nat) (hg : Follows 3 15 a g) => end_frame p e (by omega) hg
  apply finish (b := 12*z-9) (by omega) (by omega)
  intro n l r
  rcases (show n=12*z-9 ∨ n=12*z-8 ∨ n=12*z-7 ∨ n=12*z-6 ∨ n=12*z-5 by omega)
    with rfl|rfl|rfl|rfl|rfl
  · exact fixed 1 fun g hg => (q g hg).1
  · exact fixed 0 fun g hg => (q g hg).2.1
  · exact fixed 1 fun g hg => (q g hg).2.2.1
  · exact fixed 3 fun g hg => (q g hg).2.2.2.1
  exact fixed 1 fun g hg => (q g hg).2.2.2.2

end IMark.Long.SixWaves.Sharp
