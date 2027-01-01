import IMark.Research.RayTightStep

/-!
# Iterating transitions with score-dependent error and size bounds

The score and the net power of three give a strictly increasing
integer potential. The two inequalities in a ledger guarantee that
the next local certificate applies and that its error is affordable.
The size bound only uses the backward estimate from `scaled_step`.
-/

namespace IMark.Long.Front.Config

variable {g : Config}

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

/-- A certified ledger transports every sufficiently large extra zero
to any higher multiplicative interval. Its initial score controls
both the size threshold and the final error. -/
theorem Ledger.climb (l : Ledger g) (jump : g.Jump) (fixed : g.Fixed)
    (init : ∀ x : Nat, g.Extra x → g.Valid x 0)
    (x n E : Nat) (hx : 1940315 ≤ x) (hxn : x ≤ n) (ha : g.Extra x)
    (hf : l.floor (g.score 0 (x%30)) ≤ x)
    (hd : l.error (g.score 0 (x%30)) ≤ E) (hp : E < x) :
    ∃ y u v : Nat, n ≤ y ∧ y < 3457*n ∧ g.Extra y ∧ u ≤ 7 ∧
      2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E := by
  have done {z u e : Nat} (hl : g.Valid z u) (hz : n ≤ z) (hhi : z < 3457*n)
      (h₁ : 3^9*(2^u*z+l.error (g.score u (z%30))) ≤ 3^e*(x+E))
      (h₂ : 3^e*x+3^9*(l.error (g.score u (z%30))) ≤ 3^9*(2^u*z)+3^e*E) :
      ∃ y u v : Nat, n ≤ y ∧ y < 3457*n ∧ g.Extra y ∧ u ≤ 7 ∧
        2^u*y ≤ 3^v*(x+E) ∧ 3^v*x ≤ 2^u*y + 3^v*E := by
    obtain ⟨v,lo,hi⟩ := finish hp (Nat.le_trans (by omega) (decorated hl).1) h₁ h₂
    exact ⟨z,u,v,hz,hhi,hl.1,hl.2.1,lo,hi⟩
  have go (k z u e : Nat) (hl : g.Valid z u)
      (hsize : l.floor (g.score u (z%30)) ≤ 2^u*z) (hhi : z < 3457*n)
      (hk : 8*(3^9*(128*n)) + g.score u (z%30) ≤ 8*e+k)
      (he : g.score u (z%30) ≤ 8*e)
      (h₁ : 3^9*(2^u*z+l.error (g.score u (z%30))) ≤ 3^e*(x+E))
      (h₂ : 3^e*x+3^9*(l.error (g.score u (z%30))) ≤ 3^9*(2^u*z)+3^e*E) :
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
      have hgate := l.guard u (z%30) hl.2.1 (by omega) hl.2.2
      have hmin := Nat.le_of_mul_le_mul_left (Nat.le_trans hgate hsize)
        (Nat.pow_pos (by decide : 0 < 2))
      obtain ⟨y,v,w,hy,hw,hs,ht,ht'⟩ := scaled_step jump fixed z u hmin hl
      obtain ⟨pf,pe⟩ := l.pay u (z%30) _ w hl.2.1 (by omega) hl.2.2 hy.2.2 hw hs
      have hh : 27 * 3^(e+w-3) = 3^w * 3^e := by
        rw [show 27=3^3 by decide,← Nat.pow_add,← Nat.pow_add]
        congr 1
        omega
      rw [Nat.add_assoc] at ht pe
      obtain ⟨hr,hr'⟩ := reserve h₁ h₂ hh pe ht (by omega)
      have hy' := (decorated hy).1
      have hw' : 3^w ≤ 729 := Nat.pow_le_pow_right (by decide : 0 < 3) hw
      have hup := Nat.mul_le_mul_right (2^u*z) hw'
      have hcap := Nat.mul_le_mul hw' (Nat.mul_le_mul_right 540
        (Nat.pow_le_pow_right (by decide : 0 < 2) hl.2.1))
      have hs₁ := Nat.mul_le_mul_left (3^w) hsize
      exact ih y v (e+w-3) hy (by omega) (by omega)
        (by omega) (by omega) hr hr'
  have hl := init x ha
  have he := hl.2.2
  exact go (8*(3^9*(128*n))) x 0 9 hl
    (by simpa using hf) (by omega)
    (by omega) (by omega) (by simp; omega) (by simp; omega)

end IMark.Long.Front.Config
