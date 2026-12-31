import IMark.Research.Transfer14FrontFixed

/-!
# Unconditional scored steps from the two local tests

A move of thirty adds six to the nearest block index. Within eighteen
moves there is a positive shift whose block index modulo 108 belongs
to {1,…,6}. If the ordinary test has still not produced a scored step,
that shifted position and both of its neighbours are extra. The test
with prescribed clocks then produces a scored step.
-/

namespace IMark.Long.Front.Config

variable {g : Config} {x i d : Nat}

private theorem shifted (hi : i ≤ 7) (hd : d ≤ 18)
    (h : g.Next (x+30*d) i 2000000) : g.Next x i 52388480 := by
  obtain ⟨y,v,w,hv,hw,hs,hl,hr⟩ := h
  rw [show (x+30*d)%30 = x%30 by omega] at hs
  have lo : 3^w ≤ 729 := Nat.pow_le_pow_right (by decide) hw
  have up : 2^i ≤ 128 := Nat.pow_le_pow_right (by decide) hi
  have he := Nat.mul_le_mul lo (Nat.mul_le_mul up (Nat.mul_le_mul_left 30 hd))
  rw [Nat.mul_add (2^i),Nat.mul_add (3^w)] at hl hr
  exact ⟨y,v,w,hv,hw,hs,by omega,by omega⟩

private theorem clock_shift (hx : 54000 ≤ x) :
    ∃ d, 1 ≤ d ∧ d ≤ 18 ∧
      ((x+30*d+2)/5)%108 = (((x+30*d)%30+2)/5+5)%6+1 := by
  refine ⟨18 - (((x+2)/5 - 1)/6)%18,by omega,by omega,?_⟩
  omega

/-- The constant is 2000000 plus 3^6 · 2^7 · 30 · 18. -/
theorem advance_fixed (jump : g.Jump) (fixed : g.Fixed) : g.Steps 54000 52388480 := by
  intro x i hx hi
  apply Classical.byContradiction
  intro no
  have along (j : Nat) (hj : j ≤ 19) : g.Valid (x+30*j) i := by
    induction j with
    | zero => simpa using hi
    | succ j ih =>
      have h₀ := ih (by omega)
      have h₁ := (jump _ _ (by omega) h₀).resolve_right
        (fun he => no (shifted hi.2.1 (by omega) he))
      refine ⟨by rwa [Nat.mul_succ,← Nat.add_assoc],hi.2.1,?_⟩
      rw [show (x+30*(j+1))%30 = x%30 by omega]
      exact hi.2.2
  obtain ⟨d,hd,hd',hc⟩ := clock_shift hx
  apply no
  apply shifted hi.2.1 hd'
  apply fixed _ _ (by omega) (along d (by omega)) _ _ hc
  · rw [show x+30*d-30 = x+30*(d-1) by omega]
    exact (along (d-1) (by omega)).1
  · rw [show x+30*d+30 = x+30*(d+1) by omega]
    exact (along (d+1) (by omega)).1

end IMark.Long.Front.Config
