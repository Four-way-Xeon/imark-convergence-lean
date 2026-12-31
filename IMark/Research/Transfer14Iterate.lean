import IMark.Research.Transfer14FrontCommon

/-!
# Climbing to an arbitrary target by bounded-error steps

Write z = 2^u*x for the weighted position and r for the score.
The function F used below increases strictly and satisfies F(r+8) = 3*F(r).
Thus a step with r'+25 ≤ r+8*w gives 27*F(r') + 1 ≤ 3^w*F(r).
A reserve of C*F(r) at the current point pays the next error C and
still leaves the required reserve C*F(r') at the new point.

The exponent e starts at nine, so the net change of scale 3^(e-9)
can be tracked with natural numbers even when some steps go backwards.
The quantity 8*e-r increases at every step. Until the physical position
reaches n the error comparison bounds e, so the climb terminates.
-/

namespace IMark.Long.Front.Config

variable {g : Config}

private def F (r : Nat) := 3^(r/8) * (4+r%8)

private theorem rise (r : Nat) : F r < F (r+1) := by
  unfold F
  have hp : 0 < 3^(r/8) := Nat.pow_pos (by decide)
  by_cases h : r%8 = 7
  · rw [show (r+1)/8 = r/8+1 by omega, Nat.pow_succ, h,
      show (r+1)%8 = 0 by omega]
    omega
  · rw [show (r+1)/8 = r/8 by omega]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp

private theorem mono {a b : Nat} (h : a ≤ b) : F a ≤ F b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt (rise (a+d)))

private theorem scale (r w : Nat) : F (r+8*w) = 3^w * F r := by
  unfold F
  rw [show (r+8*w)/8 = w+r/8 by omega, show (r+8*w)%8 = r%8 by omega,
    Nat.pow_add, Nat.mul_assoc]

private theorem pay {r s w : Nat} (h : s+25 ≤ r+8*w) (K : Nat) :
    27*(F s*K) + K ≤ 3^w*(F r*K) := by
  have hi := Nat.lt_of_lt_of_le (rise (s+8*3)) (mono h)
  rw [scale,scale] at hi
  have hj := Nat.mul_le_mul_right K hi
  rwa [Nat.succ_mul,Nat.mul_assoc,Nat.mul_assoc] at hj

private theorem decorated {x u : Nat} (h : g.Valid x u) :
    x ≤ 2^u*x ∧ 2^u*x ≤ 128*x := by
  constructor
  · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.2.1)

private theorem reserve {x z y E C R S t s q : Nat}
    (hl : 3^9*(z+R) ≤ t*(x+E)) (hr : t*x+3^9*R ≤ 3^9*z+t*E)
    (hs : 27*s = q*t) (hp : 27*S+C ≤ q*R)
    (ha : 27*y ≤ q*z+C) (hb : q*z ≤ 27*y+C) :
    3^9*(y+S) ≤ s*(x+E) ∧ s*x+3^9*S ≤ 3^9*y+s*E := by
  have a := Nat.mul_le_mul_left q hl
  have b := Nat.mul_le_mul_left q hr
  rw [Nat.mul_left_comm q (3^9), Nat.mul_add q z, ← Nat.mul_assoc q t, ← hs] at a
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm q (3^9),
    Nat.mul_left_comm q (3^9), ← Nat.mul_assoc q t x, ← Nat.mul_assoc q t E, ← hs] at b
  simp only [Nat.mul_assoc] at a b
  omega

private theorem finish {x z R e E : Nat} (hp : E < x) (hx : x ≤ z)
    (hl : 3^9*(z+R) ≤ 3^e*(x+E))
    (hr : 3^e*x+3^9*R ≤ 3^9*z+3^e*E) :
    ∃ v : Nat, z ≤ 3^v*(x+E) ∧ 3^v*x ≤ z+3^v*E := by
  have he : 9 ≤ e := by
    apply Classical.byContradiction
    intro h
    have := Nat.mul_le_mul_right (x+E)
      (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : e ≤ 8))
    omega
  refine ⟨e-9,?_⟩
  have h : 3^e = 3^9 * 3^(e-9) := by rw [← Nat.pow_add,Nat.add_sub_of_le he]
  rw [h,Nat.mul_assoc] at hl
  rw [h,Nat.mul_assoc,Nat.mul_assoc] at hr
  omega

/-- Every extra zero above the threshold has a descendant in [n,3457n).
The approximation error is measured back at the starting position. -/
theorem climb_bound {B C : Nat} (h : g.Steps B C)
    (init : ∀ x : Nat, g.Extra x → g.Valid x 0)
    (x n : Nat) (hx : 78732*(128*B+C+1) ≤ x) (hxn : x ≤ n) (ha : g.Extra x) :
    ∃ y u v : Nat, n ≤ y ∧ y < 3457*n ∧ g.Extra y ∧ u ≤ 7 ∧
      2^u*y ≤ 3^v*(x+78732*C) ∧ 3^v*x ≤ 2^u*y + 3^v*(78732*C) := by
  let K := 128*B+C+1
  let E := 78732*C
  have hp : E < x := by unfold E; omega
  have done {z u e : Nat} (hl : g.Valid z u) (hz : n ≤ z) (hhi : z < 3457*n)
      (h₁ : 3^9*(2^u*z+F (g.score u (z%30))*C) ≤ 3^e*(x+E))
      (h₂ : 3^e*x+3^9*(F (g.score u (z%30))*C) ≤ 3^9*(2^u*z)+3^e*E) :
      ∃ y u v : Nat, n ≤ y ∧ y < 3457*n ∧ g.Extra y ∧ u ≤ 7 ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E := by
    obtain ⟨v,lo,hi⟩ := finish hp (Nat.le_trans (by omega) (decorated hl).1) h₁ h₂
    exact ⟨z,u,v,hz,hhi,hl.1,hl.2.1,lo,hi⟩
  have go (k z u e : Nat) (hl : g.Valid z u)
      (hsize : F (g.score u (z%30))*K ≤ 2^u*z) (hhi : z < 3457*n)
      (hk : 8*(3^9*(128*n)) + g.score u (z%30) ≤ 8*e+k)
      (he : g.score u (z%30) ≤ 8*e)
      (h₁ : 3^9*(2^u*z+F (g.score u (z%30))*C) ≤ 3^e*(x+E))
      (h₂ : 3^e*x+3^9*(F (g.score u (z%30))*C) ≤ 3^9*(2^u*z)+3^e*E) :
      ∃ y u v : Nat, n ≤ y ∧ y < 3457*n ∧ g.Extra y ∧ u ≤ 7 ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E := by
    induction k generalizing z u e with
    | zero =>
      have hq := Nat.mul_le_mul_left (3^e) hp
      rw [Nat.mul_succ] at hq
      have : e < 3^e := Nat.lt_pow_self (by decide)
      have hz := (decorated hl).2
      exact done hl (by omega) hhi h₁ h₂
    | succ k ih =>
      by_cases hz : n ≤ z
      · exact done hl hz hhi h₁ h₂
      have hlo := (decorated hl).2
      have hi : 4*K ≤ F (g.score u (z%30))*K :=
        Nat.mul_le_mul_right K (mono (Nat.zero_le _))
      obtain ⟨y,v,w,hy,hw,hs,ht,ht'⟩ := h z u (by unfold K at *; omega) hl
      have hh : 27 * 3^(e+w-3) = 3^w * 3^e := by
        rw [show 27=3^3 by decide,← Nat.pow_add,← Nat.pow_add]
        congr 1
        omega
      obtain ⟨hr,hr'⟩ := reserve h₁ h₂ hh (pay hs C) ht ht'
      have hy' := (decorated hy).1
      have hup := Nat.mul_le_mul_right (2^u*z)
        (Nat.pow_le_pow_right (by decide : 0 < 3) hw)
      have hs₁ := Nat.mul_le_mul_left (3^w) hsize
      have hs₂ := pay hs K
      exact ih y v (e+w-3) hy (by unfold K at *; omega) (by omega)
        (by omega) (by omega) hr hr'
  have hl := init x ha
  have he := hl.2.2
  have hv : F (g.score 0 (x%30)) ≤ 78732 := mono he
  have hd : F (g.score 0 (x%30))*C ≤ E := Nat.mul_le_mul_right C hv
  exact go (8*(3^9*(128*n))) x 0 9 hl
    (by simpa using Nat.le_trans (Nat.mul_le_mul_right K hv) hx) (by omega)
    (by omega) (by omega) (by simp; omega) (by simp; omega)

/-- A single fixed error in the units of the initial position suffices
for every later scale. The numerator exponent is unrestricted, while
the denominator is always one of eight powers of two. -/
theorem climb {B C : Nat} (h : g.Steps B C)
    (init : ∀ x : Nat, g.Extra x → g.Valid x 0) :
    ∃ B' E M : Nat, ∀ x n : Nat, B' ≤ x → x ≤ n → g.Extra x →
      ∃ y u v : Nat, n ≤ y ∧ y < M*n ∧ g.Extra y ∧ u ≤ 7 ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E :=
  ⟨_,_,_,climb_bound h init⟩

end IMark.Long.Front.Config
