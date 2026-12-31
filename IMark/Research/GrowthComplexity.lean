import IMark.Research.GrowthBits
import IMark.Research.GrowthMass

/-!
# Quadratic complexity from sparse losing centres

In either starred game the ordinary subtraction options of a
multiple of five are both losing. Its true value then alternates
between 1 and 2 as a factor of 2 or 3 is removed, provided the same
rule holds all the way down. Simultaneous avoidance of exceptional
zeros gives exactly this control on arbitrarily long intervals.
-/

namespace IMark.Long.GrowthBits

open IMark.Dyadic
open IMark.Ternary (LowerDensity)
open IMark.Pair (bit)
open Complexity

variable {u v B A L m t n : Nat}

def symbol (b : Bool) : Nat := if b then 2 else 1

theorem symbol_inj {a b : Bool} (e : symbol a = symbol b) : a = b := by
  cases a <;> cases b <;> simp_all [symbol]

/-- The two subtraction options are zero. All available exact
quotients of 5m, if any, have the opposite symbol. -/
theorem center_rule (hu : 0 < u) (hv : u < v) (hm : v ≤ 5*m)
    (left : value u v (5*m-v) = 0) (right : value u v (5*m-u) = 0) :
    Rule (fun x => value u v (5*x)) symbol m := by
  intro b core half third
  change value u v (5*m) = symbol b
  rw [real_follows hu hv 0 _ (by omega),left,right]
  have pos : 0 < 5*m := by omega
  by_cases h₂ : 2 ∣ m
  · have d₂ : 2 ∣ 5*m := by omega
    have e₂ : value u v (5*m/2) = symbol (!b) := by
      rw [show 5*m/2 = 5*(m/2) by omega]; exact half h₂
    by_cases h₃ : 3 ∣ m
    · have d₃ : 3 ∣ 5*m := by omega
      have e₃ : value u v (5*m/3) = symbol (!b) := by
        rw [show 5*m/3 = 5*(m/3) by omega]; exact third h₃
      simp [divValues, divisions, pos, d₂, d₃, e₂, e₃]
      cases b <;> decide
    · have d₃ : ¬ 3 ∣ 5*m := by omega
      simp [divValues, divisions, pos, d₂, d₃, e₂]
      cases b <;> decide
  · have d₂ : ¬ 2 ∣ 5*m := by omega
    by_cases h₃ : 3 ∣ m
    · have d₃ : 3 ∣ 5*m := by omega
      have e₃ : value u v (5*m/3) = symbol (!b) := by
        rw [show 5*m/3 = 5*(m/3) by omega]; exact third h₃
      simp [divValues, divisions, pos, d₂, d₃, e₃]
      cases b <;> decide
    · have d₃ : ¬ 3 ∣ 5*m := by omega
      simp [divValues, divisions, pos, d₂, d₃, core h₂ h₃]
      decide

/-- It suffices to control the smooth divisors of 6^L. -/
def Fan (u B L : Nat) : Prop :=
  ∀ A, A ∣ 6^L → ∀ y, 5*A*B ≤ y+(5*L+10) → y ≤ 5*A*B+(5*L+10) → ¬ Extra u y

private theorem Fan.ordinary_near (g : Fan u B L) (hu : u = 1 ∨ u = 2)
    (hB : 12 ≤ B) (hA : A ∣ 6^L) (six : 6 ∣ A)
    (ht : t ≤ L) (lo : 5*(A*B+t) ≤ n+4) (hi : n ≤ 5*(A*B+t)) :
    Ordinary u n := by
  have pos := Nat.pos_of_dvd_of_pos hA (Nat.pow_pos (by decide))
  have bound := Nat.le_mul_of_pos_left B pos
  apply ordinary hu (by omega)
  · intro y hy hy'
    apply g A hA
    all_goals rw [Nat.mul_assoc]; omega
  · intro _
    have h₂ : 2 ∣ A := by omega
    have eq : 2*(A/2*B) = A*B := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' h₂]
    apply g (A/2) (Nat.dvd_trans ⟨2,by rw [Nat.mul_comm,Nat.mul_div_cancel' h₂]⟩ hA)
    all_goals rw [Nat.mul_assoc]; omega
  · intro _
    have h₃ : 3 ∣ A := by omega
    have eq : 3*(A/3*B) = A*B := by rw [← Nat.mul_assoc,Nat.mul_div_cancel' h₃]
    apply g (A/3) (Nat.dvd_trans ⟨3,by rw [Nat.mul_comm,Nat.mul_div_cancel' h₃]⟩ hA)
    all_goals rw [Nat.mul_assoc]; omega

theorem Fan.grid (g : Fan u B L) (hu : u = 1 ∨ u = 2) (hB : 12 ≤ B) :
    Grid (fun x => value u (5-u) (5*x)) symbol B L := by
  intro A hA six t ht hl
  apply center_rule (by omega) (by omega) (by omega)
  · exact (g.ordinary_near hu hB hA six hl (by omega) (by omega)).mpr (by omega)
  · exact (g.ordinary_near hu hB hA six hl (by omega) (by omega)).mpr (by omega)

theorem fan_of_clear (g : Clear (Extra u) B (5*6^L) (5*L+10)) : Fan u B L := by
  intro A hA
  have pp : 0 < 6^L := Nat.pow_pos (by decide)
  have pos := Nat.pos_of_dvd_of_pos hA pp
  exact g (5*A) (by omega) (Nat.mul_le_mul_left 5 (Nat.le_of_dvd pp hA))

/-- Long exact copies on the multiples of five, under the single
hypothesis that the losing multiples have lower density zero. -/
theorem center_copies (hu : u = 1 ∨ u = 2)
    (sparse : ¬ LowerDensity (fun m => value u (5-u) (5*m) = 0)) :
    Copies (fun x => value u (5-u) (5*x)) symbol := by
  have no : ¬ LowerDensity (Extra u) := fun h => sparse (GrowthMass.centers_density hu h)
  apply copies_of_grids
  intro L R
  obtain ⟨B,hB,g⟩ := avoid no (5*6^L) (5*L+10) (R+12)
  exact ⟨B,by omega,(fan_of_clear g).grid hu (by omega)⟩

variable {b i j : Nat} {f : Nat → Nat}

/-- Even a word revealing just which of 1 and 2 occurs at a centre
is nonautomatic. Its other values, including off-centre, are free. -/
theorem separate_12 (h : Copies (fun x => value u v (5*x)) symbol)
    (diff : i ≠ j) (one : ∀ n, value u v (5*n) = 1 → f (5*n) = i)
    (two : ∀ n, value u v (5*n) = 2 → f (5*n) = j) (hb : 1 < b) :
    ¬ Automatic b f := by
  let c (z : Bool) := if z then j else i
  have inj : ∀ {a b}, c a = c b → a = b := by
    intro a b
    cases a <;> cases b <;> simp [c,diff,Ne.symm diff]
  have copies : Copies (fun x => f (5*x)) c := by
    intro L R
    obtain ⟨x,hx,word⟩ := h L R
    refine ⟨x,hx,?_⟩
    intro r hr
    have e := word r hr
    cases he : bit (x+r)
    · rw [he] at e
      exact one _ e
    · rw [he] at e
      exact two _ e
  exact copies.not_automatic inj (by decide) hb

/-- An explicit quadratic lower bound for every factor length,
including lengths below 270. -/
theorem quadratic (h : Copies (fun x => value u v (5*x)) symbol) (L : Nat) :
    L^2 ≤ 540^2 * factorCount u v L := by
  by_cases large : 270 ≤ L
  · have hz : L ≤ 540*(L/270) := by omega
    have hsq := Nat.pow_le_pow_left hz 2
    rw [Nat.mul_pow] at hsq
    exact Nat.le_trans hsq (Nat.mul_le_mul_left _
      (h.many_blocks symbol_inj (by decide) (by omega)))
  · have h₁ : 1 ≤ factorCount u v L := by
      have hmem : blockId u v L 0 ∈ dictionary u v L := mem_dictionary.mpr ⟨0,rfl⟩
      exact List.length_pos_of_mem hmem
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega : L ≤ 540) 2)
      (Nat.le_mul_of_pos_right _ h₁)

/-- Apply the sparse case to either starred game. -/
theorem star_copies (g : Rank.Star u v)
    (sparse : ¬ LowerDensity (fun m => value u v (5*m) = 0)) :
    Copies (fun x => value u v (5*x)) symbol := by
  have hv : v = 5-u := by unfold Rank.Star at g; omega
  subst v
  exact center_copies (by unfold Rank.Star at g; omega) sparse

theorem quadratic_of_sparse (g : Rank.Star u v)
    (sparse : ¬ LowerDensity (fun m => value u v (5*m) = 0)) (L : Nat) :
    L^2 ≤ 540^2 * factorCount u v L :=
  quadratic (star_copies g sparse) L

theorem not_automatic_of_sparse_centers (g : Rank.Star u v)
    (sparse : ¬ LowerDensity (fun m => value u v (5*m) = 0)) (hb : 1 < b) :
    ¬ Automatic b (value u v) :=
  (star_copies g sparse).not_automatic symbol_inj (by decide) hb

end IMark.Long.GrowthBits
