import IMark.Research.PhaseScale

/-!
# Approximating large integers while preserving the residue modulo five

Products of powers of two and three that are congruent to one modulo
five have vanishing relative gaps. Take fourth powers of two nearby
smooth factors and use their ratio to bridge a factor of sixteen.
The proof works entirely with integers.
-/

namespace IMark.Long.OffsetGrid

variable {a b d e k m n : Nat}

inductive Factor : Nat → Prop
  | one : Factor 1
  | two {d : Nat} : Factor d → Factor (2*d)
  | three {d : Nat} : Factor d → Factor (3*d)

theorem Factor.pos (h : Factor d) : 0 < d := by induction h <;> omega

theorem Factor.mul (h : Factor d) (h' : Factor e) : Factor (d*e) := by
  induction h with
  | one => simpa using h'
  | two _ ih => rw [Nat.mul_assoc]; exact ih.two
  | three _ ih => rw [Nat.mul_assoc]; exact ih.three

theorem Factor.pow (h : Factor d) (n : Nat) : Factor (d^n) := by
  induction n with
  | zero => exact .one
  | succ n ih => rw [Nat.pow_succ]; exact ih.mul h

theorem Factor.unit (h : Factor d) : d%5 ≠ 0 := by induction h <;> omega

private theorem from_smooth (h : PhaseScale.Smooth d) : Factor d := by
  obtain ⟨i,j,rfl⟩ := h
  exact ((Factor.one.two.two).pow i).mul ((Factor.one.three).pow j)

structure Preserving (d : Nat) : Prop where
  factor : Factor d
  mod : d%5 = 1

theorem Preserving.mul (h : Preserving d) (h' : Preserving e) : Preserving (d*e) := by
  refine ⟨h.factor.mul h'.factor,?_⟩
  rw [Nat.mul_mod,h.mod,h'.mod]

theorem Preserving.pow (h : Preserving d) (n : Nat) : Preserving (d^n) := by
  refine ⟨h.factor.pow n,?_⟩
  rw [Nat.pow_mod, h.mod, Nat.one_pow]

private theorem fourth (h : Factor d) : Preserving (d^4) := by
  refine ⟨h.pow 4,?_⟩
  have hu := h.unit
  rw [Nat.pow_mod]
  have e : d%5 = 1 ∨ d%5 = 2 ∨ d%5 = 3 ∨ d%5 = 4 := by omega
  rcases e with he|he|he|he <;> rw [he] <;> decide

private theorem close (k : Nat) (hk : 0 < k) :
    ∃ a b, Preserving a ∧ Preserving b ∧ a < b ∧ k*b ≤ (k+1)*a := by
  obtain ⟨x,y,hx,hy,hxy,h,_⟩ := PhaseScale.close (8*k) (by omega)
  have grow (i : Nat) (hi : i ≤ 4) : 4*k*y^i ≤ (4*k+i)*x^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step : (4*k+i)*y ≤ (4*k+i+1)*x := by
        have h₁ := Nat.mul_le_mul_right (y-x) (by omega : 4*k+i ≤ 8*k)
        rw [Nat.mul_sub, Nat.mul_sub] at h₁
        rw [Nat.succ_mul (8*k)] at h
        rw [Nat.succ_mul (4*k+i)]
        omega
      calc
        _ = 4*k*y^i*y := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (4*k+i)*x^i*y := Nat.mul_le_mul_right _ (ih (by omega))
        _ = (4*k+i)*y*x^i := by ac_rfl
        _ ≤ (4*k+i+1)*x*x^i := Nat.mul_le_mul_right _ step
        _ = _ := by rw [Nat.pow_succ]; ac_rfl
  refine ⟨x^4,y^4,fourth (from_smooth hx),fourth (from_smooth hy),
    Nat.pow_lt_pow_left hxy (by decide),?_⟩
  have h₄ := grow 4 (Nat.le_refl _)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc] at h₄
  rw [Nat.succ_mul]
  omega

def Near (k m n : Nat) : Prop :=
  ∃ d, Preserving d ∧ d*m ≤ n ∧ k*(n+1) ≤ (k+1)*(d*m)

private theorem Near.scale (h : Near k (a*m) n) (ha : Preserving a) : Near k m n := by
  obtain ⟨d,hd,hl,hu⟩ := h
  exact ⟨d*a, hd.mul ha, by rwa [Nat.mul_assoc], by rwa [Nat.mul_assoc]⟩

private theorem bridge (ha : Preserving a) (hb : Preserving b)
    (h : k*b ≤ (k+1)*a) (p : Nat)
    (hl : a^p*m ≤ n) (hu : n < b^p*m) : Near k m n := by
  induction p generalizing m with
  | zero => simp at hl hu; omega
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_assoc] at hl hu
    by_cases he : a^p*(b*m) ≤ n
    · exact (ih he hu).scale hb
    refine ⟨a^p*a, (ha.pow _).mul ha, by rwa [Nat.mul_assoc], ?_⟩
    calc
      _ ≤ k*(a^p*(b*m)) := Nat.mul_le_mul_left _ (by omega)
      _ = k*b*(a^p*m) := by ac_rfl
      _ ≤ (k+1)*a*(a^p*m) := Nat.mul_le_mul_right _ h
      _ = _ := by ac_rfl

/-- Approximation from below with the factor restricted to 1 modulo five. -/
theorem dense (k m : Nat) (hk : 0 < k) (hm : 0 < m) :
    ∃ N, ∀ n, N ≤ n → Near k m n := by
  obtain ⟨a,b,ha,hb,lt,h⟩ := close k hk
  obtain ⟨r,_,h₁,_⟩ := PhaseScale.overtakes ha.factor.pos lt
  let p := (r+1)*4
  have h₂ : 16*a^p ≤ b^p := by
    have h₃ := Nat.pow_le_pow_left h₁ 4
    rwa [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at h₃
  let L := a^p*m
  have hp : 0 < L := Nat.mul_pos (Nat.pow_pos ha.factor.pos) hm
  refine ⟨L,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases he : n < 16*L
    · apply bridge ha hb h p hn
      exact Nat.lt_of_lt_of_le he (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right m h₂)
    obtain ⟨d,hd,hl,hu⟩ := ih (n/16) (by omega) (by omega)
    have h16 : Preserving 16 := ⟨Factor.one.two.two.two.two,by decide⟩
    refine ⟨16*d,h16.mul hd,by rw [Nat.mul_assoc]; omega,?_⟩
    calc
      _ ≤ k*(16*(n/16+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = 16*(k*(n/16+1)) := by ac_rfl
      _ ≤ 16*((k+1)*(d*m)) := Nat.mul_le_mul_left _ hu
      _ = _ := by ac_rfl

end IMark.Long.OffsetGrid
