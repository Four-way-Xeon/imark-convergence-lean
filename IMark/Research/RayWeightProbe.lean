import IMark.Research.GrowthWeight

/-!
# Sparse probes of a high-weight interval

The full two-prime comparison word is unnecessary for distinguishing
two blocks. A single position whose only removable prime is p=2 or 3
suffices when it avoids a short exceptional interval modulo 3^k.
The same safety margin works through all its exact divisions by p.
-/

namespace IMark.Long.OffsetGrid.WeightPair

open Rank GrowthBits GrowthWeight

variable {u v x k p a Q D y : Nat}

/-- The exceptional interval is deliberately asymmetric. The lower
side also covers the shift by five in the second game's local rule. -/
def Near (Q D x : Nat) := ∃ z, Q ∣ z ∧ z ≤ 2*x+10*D ∧ 2*x ≤ z+70*D

theorem Near.grow (h : Near Q D x) {E : Nat} (le : D ≤ E) : Near Q E x := by
  obtain ⟨z,d,_,_⟩ := h
  exact ⟨z,d,by omega,by omega⟩

theorem Near.times (h : Near Q D x) (p : Nat) : Near Q (p*D) (p*x) := by
  obtain ⟨z,d,l,r⟩ := h
  have a := Nat.mul_le_mul_left p l
  have b := Nat.mul_le_mul_left p r
  rw [Nat.mul_add,Nat.mul_left_comm p 2,Nat.mul_left_comm p 10] at a
  rw [Nat.mul_add,Nat.mul_left_comm p 2,Nat.mul_left_comm p 70] at b
  exact ⟨_,Nat.dvd_mul_left_of_dvd d p,a,b⟩

def radius (k : Nat) := 13001*3^k

theorem flanks (g : Star u v) (h : Zone u v x (radius k)) (far : ¬ Near (3^k) 1 x) :
    Rule (value u v) symbol x := by
  have h₀ := g
  have left := h.left
  have pos : 0 < 3^k := Nat.pow_pos (by decide)
  unfold radius at left
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let i := 2*x/3^k
    have l : 3^k*i+15 < 2*x := by
      apply Nat.lt_of_not_ge
      intro e
      exact far ⟨_,Nat.dvd_mul_right (3^k) i,Nat.le_trans (Nat.mul_div_le _ _) (by omega),
        by omega⟩
    have r : 2*x+10 < 3^k*i+3^k := by
      have a := Nat.lt_mul_div_succ (2*x) pos
      rw [Nat.mul_succ] at a
      apply Nat.lt_of_not_ge
      intro e
      exact far ⟨_,Nat.dvd_add (Nat.dvd_mul_right (3^k) i) (Nat.dvd_refl _),e,
        by unfold i;omega⟩
    have top : Waves14.Zone x (radius k) := ⟨h.left,h.high⟩
    have old : Waves14.Zone (x-5) (76*3^k) :=
      top.sub (by unfold radius;omega) (by unfold radius;omega) (by omega)
    have now := Waves14.regular (t := i) (top.trim (by unfold radius;omega : 76*3^k ≤ _))
      (by omega) r
    have back := Waves14.regular (t := i) old (by omega) (by omega)
    exact local_rule h₀ (by omega) (by rw [show x-4=x-5+1 by omega];exact back.2) now.1
  have top : Waves23.Zone x (radius k) := ⟨h.left,h.high⟩
  have old : Waves23.Zone (x-5) (13000*3^k) :=
    top.sub (by unfold radius;omega) (by unfold radius;omega) (by omega)
  have avoid : ¬Waves23.Near (x-5) k := by
    rintro ⟨z,d,l,r⟩
    exact far ⟨_,Nat.dvd_mul_left_of_dvd d 2,by omega,by omega⟩
  have both := Waves23.regular old avoid
  apply local_rule h₀ (by omega)
  · rw [show x-3=x-5+2 by omega];exact both.1
  rw [show x-2=x-5+3 by omega];exact both.2

def shade : Nat → Bool
  | 0 => false
  | i+1 => !shade i

def Core (x : Nat) := ¬2 ∣ x ∧ ¬3 ∣ x

/-- No restriction is placed on the size of x. Only its two relevant
prime factors must have been removed. -/
theorem probe (g : Star u v) (prime : p=2 ∨ p=3) (unit : Core x)
    (z : Zone u v (p^a*x) (p^a*radius k))
    (far : ¬ Near (3^k) (p^a) (p^a*x)) :
    value u v (p^a*x) = symbol (shade a) := by
  induction a with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at z far ⊢
    exact flanks g z far false (fun _ _ => rfl)
      (fun d => False.elim (unit.1 d)) (fun d => False.elim (unit.2 d))
  | succ a ih =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_assoc] at z
    rw [Nat.pow_succ',Nat.mul_assoc] at far ⊢
    have pos : 0 < p*p^a := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have sub : radius k ≤ p*(p^a*radius k) := by
      rw [← Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ pos
    have here := flanks g (k := k) (x := p*(p^a*x))
      (z.sub (by omega) (by omega) rfl) (fun h => far (h.grow pos))
    have low : ¬ Near (3^k) (p^a) (p^a*x) := fun h => far (h.times p)
    rcases prime with rfl|rfl
    · have child := ih (z.half rfl (Nat.le_refl _)) low
      have no : ¬3 ∣ 2^(a+1)*x := by
        intro h
        exact unit.2 (((by decide : Nat.Coprime 3 2).pow_right (a+1)).dvd_of_dvd_mul_left h)
      rw [Nat.pow_succ',Nat.mul_assoc] at no
      apply here
      · omega
      · intro _
        rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),shade,Bool.not_not]
        exact child
      exact fun d => False.elim (no d)
    have child := ih (z.third rfl (Nat.le_refl _)) low
    have no : ¬2 ∣ 3^(a+1)*x := by
      intro h
      exact unit.1 (((by decide : Nat.Coprime 2 3).pow_right (a+1)).dvd_of_dvd_mul_left h)
    rw [Nat.pow_succ',Nat.mul_assoc] at no
    apply here
    · omega
    · exact fun d => False.elim (no d)
    intro _
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 3),shade,Bool.not_not]
    exact child

end IMark.Long.OffsetGrid.WeightPair
