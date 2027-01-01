import IMark.Research.SixWavesSharpThree
import IMark.Research.SixWavesSharpEight
import IMark.Research.SixWavesSharpTwelve
import IMark.Research.SixWavesSharpGap

/-!
# A sharp affine bound for large starts

One scale covers 6z-91 ≤ a ≤ 36z-92. The first four windows
give strict inequality in 2t ≤ 3a+380 for absolute time t.
The last one gives equality only at a = 24z-146.
-/

namespace IMark.Long.SixWaves.Sharp
variable {a z w k : Nat}

/-- A full tail with a sharp constraint on its absolute first heap. -/
def Budget (a z : Nat) : Prop :=
  ∃ t, Done a t ∧ 2*t ≤ 3*a+380 ∧ (2*t = 3*a+380 → a = start z)

theorem budget (p : Band w) (e : z = 6*w) (d : 16 ∣ z)
    (lo : 6*z ≤ a+91) (hi : a+92 ≤ 36*z) : Budget a z := by
  have := p.large
  have := p.mult
  have h : Band z := e.symm ▸ p.grow
  by_cases u : a+27 ≤ 9*z
  · exact ⟨_,three p e d u,by omega,by omega⟩
  let x := 27*w-(27*w)%144-132
  have align : x%144 = 12 := by unfold x; omega
  have size : 27*w ≤ x+275 ∧ x+132 ≤ 27*w := by unfold x; omega
  by_cases v : a+120 ≤ 3*x
  · exact ⟨_,bridge h (by omega) (by omega) align v,by omega,by omega⟩
  by_cases y : a+120 ≤ 3*(6*z-132)
  · exact ⟨_,bridge h (by omega) (by omega) (by omega) y,by omega,by omega⟩
  by_cases j : a+147 ≤ 24*z
  · exact ⟨_,eight h j,by omega,by omega⟩
  exact ⟨_,twelve p e hi,by omega,by unfold start; omega⟩

/-- These are exactly the scales used by the asymptotic certificate. -/
def scale (k : Nat) := 6*(6^k*216)

theorem band (k : Nat) : Band (scale k) := (powers k).grow

theorem cover (large : 7685 ≤ a) :
    ∃ k, 6*scale k ≤ a+91 ∧ a+92 ≤ 36*scale k := by
  have find (j : Nat) (hi : a+92 ≤ 36*scale j) :
      ∃ k, 6*scale k ≤ a+91 ∧ a+92 ≤ 36*scale k := by
    induction j with
    | zero => exact ⟨0,by unfold scale; simp; omega,hi⟩
    | succ j ih =>
      by_cases early : a+92 ≤ 36*scale j
      · exact ih early
      have e : scale (j+1) = 6*scale j := by
        unfold scale
        rw [Nat.pow_succ',Nat.mul_assoc]
      exact ⟨j+1,by omega,hi⟩
  have big : a+92 < 6^(a+92) := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by decide : 2 ≤ 6) _)
  exact find (a+92) (by unfold scale; omega)

theorem upper (large : 7685 ≤ a) : ∃ k, Budget a (scale k) := by
  obtain ⟨k,l,r⟩ := cover large
  exact ⟨k,budget (powers k) rfl (by unfold scale; omega) l r⟩

end IMark.Long.SixWaves.Sharp
