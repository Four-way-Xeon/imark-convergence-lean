import IMark.Research.RayScaleIntervals

/-!
# Explicit additive errors by interpolation of successive slopes

A bound at slope p+1 is needed only beyond its own starting shell.
Use the result for slope p up to that shell and the moving-interval
estimate afterwards. The marginal error grows linearly with p,
so the total is about half the product of the final slope and the
final onset exponent.
-/

namespace IMark.Long.Cascade.ScaleCost

open Rank Density OutcomeLoss Direction

variable {u v p j N : Nat}

def allowance (u p : Nat) := p*((rateAt u+5)*(p+1)+69)

private theorem increment (u p : Nat) :
    allowance u (p+1) = allowance u p + exponentAt u (p+1) + 10*(p+1)+14 := by
  let a := rateAt u + 5
  let b := a*(p+1)+69
  have shape : a*(p+1+1)+69 = b+a := by
    unfold b
    rw [Nat.mul_succ a (p+1)]
    omega
  change (p+1)*(a*(p+1+1)+69) =
    p*b+(rateAt u*(2*(p+1))+55)+10*(p+1)+14
  rw [shape,Nat.mul_add,Nat.succ_mul p b,Nat.mul_comm (p+1) a,
    Nat.mul_left_comm (rateAt u) 2]
  unfold b a
  rw [Nat.add_mul]
  omega

theorem explicit (g : Star u v) (low : Lower u v p) (hn : 3^j ≤ N) :
    p*j+5*count u v 0 N ≤ 2*N+7+allowance u p := by
  induction p generalizing j N with
  | zero => simpa [allowance] using count_le g 0 N
  | succ p ih =>
    have prev : Lower u v p :=
      Direction.lower g (fun _ exactSlope => Nat.le_of_lt (low.le g exactSlope))
    let e := exponentAt u (p+1)
    rw [increment]
    by_cases short : j ≤ e+10
    · have := ih prev hn
      rw [Nat.succ_mul]
      unfold e at short
      omega
    let M := 3^e
    have inside : M ≤ N := Nat.le_trans
      (Nat.pow_le_pow_right (by decide : 0 < 3) (show e ≤ j by omega)) hn
    have first := ih prev (j := e) (N := M) (Nat.le_refl _)
    have room : 3^(j-(e+10)+10)*M ≤ M+(N-M) := by
      rw [Nat.add_sub_of_le inside]
      unfold M
      rw [← Nat.pow_add,show j-(e+10)+10+e = j by omega]
      exact hn
    have last := intervals g low (by omega) M (N-M) (j-(e+10))
      (Nat.pow_pos (by decide)) (Nat.le_refl _) room
    rw [Nat.mul_succ (p+1) (j-(e+10)), Nat.mul_sub, Nat.mul_add (p+1),
      Nat.succ_mul p e,Nat.mul_comm (p+1) 10] at last
    have parts := total_add (mark u v) 0 M (N-M)
    rw [Nat.add_sub_of_le inside,Nat.zero_add] at parts
    unfold count at first last ⊢
    unfold e at first last
    omega

theorem explicit_iff (g : Star u v) :
    Lower u v p ↔ ∀ j N : Nat, 3^j ≤ N →
      p*j+5*count u v 0 N ≤ 2*N+7+allowance u p :=
  ⟨fun h _ _ => explicit g h,fun h => ⟨allowance u p,h⟩⟩

set_option maxRecDepth 4096 in
theorem explicit14 (hn : 3^j ≤ N) :
    1000*j+5*count 1 4 0 N ≤ 2*N+839908007 := by
  have h := explicit (u := 1) (v := 4) (.inl ⟨rfl,rfl⟩) prefix1000 hn
  rw [show allowance 1 1000 = 839908000 by decide +kernel,Nat.add_assoc] at h
  exact h

set_option maxRecDepth 4096 in
theorem explicit23 (hn : 3^j ≤ N) :
    1500*j+5*count 2 3 0 N ≤ 2*N+3793881007 := by
  have h := explicit (u := 2) (v := 3) (.inr ⟨rfl,rfl⟩) prefix1500 hn
  rw [show allowance 2 1500 = 3793881000 by decide +kernel,Nat.add_assoc] at h
  exact h

theorem shifted14 (hn : 3^(839909+j) ≤ N) :
    1000*j+5*count 1 4 0 N ≤ 2*N := by
  have := explicit14 hn
  omega

theorem shifted23 (hn : 3^(2529255+j) ≤ N) :
    1500*j+5*count 2 3 0 N ≤ 2*N := by
  have := explicit23 hn
  omega

end IMark.Long.Cascade.ScaleCost
