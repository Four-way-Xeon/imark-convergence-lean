import IMark.Research.ThirdLayers

/-!
# Two stopping positions in each cycle of subtraction residues

Below the common power of three it suffices to visit all four
residues modulo four. Above it the reduced steps agree modulo twelve.
Visiting all twelve residues reaches both a forced division zero
and a true zero, regardless of how many further factors of three
occur in other terms of the cycle.
-/

namespace IMark.Long.ThirdLayers

open Tracks ThirdResidues

variable {u v a j n m x y : Nat}

structure Aligned (u v a x y : Nat) : Prop where
  steps : Same u v
  left : u = 3^(a+1)*x
  right : v = 3^(a+1)*y
  odd : x%2 = 1
  unit : ¬3 ∣ x
  agree : y%12 = x%12

theorem Aligned.below (g : Aligned u v a x y) (h : j ≤ a) : Labels u v j := by
  have d := Nat.pow_dvd_pow 3 (show j+1 ≤ a+1 by omega)
  exact layers g.steps
    (Nat.dvd_trans d ⟨x,g.left⟩) (Nat.dvd_trans d ⟨y,g.right⟩)

theorem start_mono (h : j ≤ a) (u v : Nat) :
    6*start u v j ≤ start u v (a+1) := by
  rw [next]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

def Trigger (u v : Nat) (blocking : Bool) (n : Nat) : Prop :=
  if blocking then 0 ∈ divValues u v n else value u v n = 0

private theorem low_guard (g : Aligned u v a x y) (low : j ≤ a)
    (late : start u v (a+1) ≤ n) (e : Exact j n)
    (p : On j n) : value u v n = 0 := by
  have := start_mono low u v
  exact (g.below low _ (by omega) e).1 p

theorem low_stop (g : Aligned u v a x y) (low : j ≤ a) (b : Bool) :
    ∃ t < 4, ∀ n, start u v (a+1) ≤ n → Exact j n →
      (n*u)%4 = t → Trigger u v b n := by
  have odd := g.steps.odd
  have parity (m : Nat) : ((m*u)%4 = 1 → ¬2 ∣ m) ∧
      ((m*u)%4 = 2 → 2 ∣ m ∧ ¬4 ∣ m) := by
    rw [Nat.mul_mod]
    have : u%4 = 1 ∨ u%4 = 3 := by omega
    rcases this with h|h <;> rw [h] <;> omega
  cases b with
  | false =>
    refine ⟨if 2 ∣ j then 1 else 2,by split <;> decide,?_⟩
    intro n late e h
    apply low_guard g low late e
    split at h
    · exact .inl ⟨by assumption,(parity n).1 h⟩
    exact .inr ⟨by assumption,(parity n).2 h⟩
  | true =>
    by_cases even : 2 ∣ j
    · refine ⟨2,by decide,?_⟩
      intro n late e h
      obtain ⟨two,four⟩ := (parity n).2 h
      have := start_mono low u v
      have sz := big (j := j) g.steps
      have := g.steps.lt
      have z := (g.below low (n/2) (by omega) (e.half two)).1
        (.inl ⟨even,by omega⟩)
      exact List.mem_map.mpr ⟨n/2,mem_divisions.mpr
        ⟨2,by decide,by decide,by omega,two,rfl⟩,z⟩
    refine ⟨1,by decide,?_⟩
    intro n late e h
    have o := (parity n).1 h
    cases j with
    | zero => omega
    | succ j =>
      have := start_mono (j := j) (by omega : j ≤ a) u v
      exact block g.steps (g.below (by omega : j ≤ a)) (by omega) e
        (.inl ⟨by omega,by have := e.third.1; omega⟩)

private theorem mul_par (j m : Nat) (h : m%2 = 1) : ¬2 ∣ 3^j*m := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,pow_odd,h]
  decide

private theorem mul_two (j m : Nat) (h : m%4 = 2) :
    2 ∣ 3^j*m ∧ ¬4 ∣ 3^j*m := by
  have := pow_odd j
  have r : 3^j%4 = 1 ∨ 3^j%4 = 3 := by omega
  have out : (3^j*m)%4 = 2 := by
    rw [Nat.mul_mod,h]
    rcases r with e|e <;> rw [e] <;> decide
  omega

private theorem normalize (g : Aligned u v a x y) {q : Nat} :
    ((q*x)%12 = 1 → ¬3 ∣ q ∧ q%2 = 1) ∧
    ((q*x)%12 = 2 → ¬3 ∣ q ∧ q%4 = 2 ∧ q%3 ≠ x%3) ∧
    ((q*x)%12 = 11 → ¬3 ∣ q ∧ q%2 = 1 ∧ q%3 ≠ x%3 ∧ 4 ∣ q+x) := by
  have odd := g.odd
  have unit := g.unit
  have : x%12 = 1 ∨ x%12 = 5 ∨ x%12 = 7 ∨ x%12 = 11 := by omega
  rw [Nat.mul_mod]
  rcases this with h|h|h|h <;> rw [h] <;> omega

private theorem reduced {q : Nat} (g : Aligned u v a x y)
    (large : v ≤ 3^(a+1)*q) (ne : q%3 ≠ x%3) :
    Exact (a+1) (3^(a+1)*q-u) ∧ Exact (a+1) (3^(a+1)*q-v) := by
  have eq := g.agree
  have l : u ≤ 3^(a+1)*q := Nat.le_trans (Nat.le_of_lt g.steps.lt) large
  rw [g.left,Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide))] at l
  rw [g.right,Nat.mul_le_mul_left_iff (Nat.pow_pos (by decide))] at large
  rw [g.left,g.right,← Nat.mul_sub_left_distrib,← Nat.mul_sub_left_distrib]
  exact ⟨exact_mul (by omega),exact_mul (by omega)⟩

theorem top_stop (g : Aligned u v a x y) (b : Bool) :
    ∃ t < 12, ∀ q, start u v (a+1) ≤ 3^(a+1)*q →
      (q*x)%12 = t → Trigger u v b (3^(a+1)*q) := by
  have ⟨hu,hv,ou,ov,_,_⟩ := g.steps
  have prior := g.below (Nat.le_refl a)
  have sz := big (j := a) g.steps
  cases b with
  | true =>
    refine ⟨if 2 ∣ a then 1 else 2,by split <;> decide,?_⟩
    intro q late phase
    rw [next] at late
    split at phase
    · obtain ⟨unit,odd⟩ := (normalize g).1 phase
      have e := exact_mul (j := a+1) unit
      have := mul_par (a+1) q odd
      exact block g.steps prior (by omega) e
        (.inl ⟨by assumption,by have := e.third.1; omega⟩)
    obtain ⟨unit,two,_⟩ := (normalize g).2.1 phase
    have e := exact_mul (j := a+1) unit
    have := mul_two (a+1) q two
    exact block g.steps prior (by omega) e
      (.inr ⟨by assumption,by have := e.third.1; omega⟩)
  | false =>
    refine ⟨if 2 ∣ a then 2 else 11,by split <;> decide,?_⟩
    intro q late phase
    rw [next] at late
    apply (real_zero_iff hu hv (by omega)).mpr
    split at phase
    · obtain ⟨unit,two,ne⟩ := (normalize g).2.1 phase
      have e := exact_mul (j := a+1) unit
      have even := mul_two (a+1) q two
      obtain ⟨a₁,a₂⟩ := reduced g (by omega) ne
      have stop (m) (l : 3*start u v a ≤ m) (grade : Exact (a+1) m) (odd : ¬2 ∣ m) :
          value u v m ≠ 0 :=
        blocked g.steps prior l grade (.inl ⟨by assumption,by have := grade.third.1; omega⟩)
      refine ⟨stop _ (by omega) a₂ (by omega),stop _ (by omega) a₁ (by omega),?_⟩
      intro gate
      rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
      · exact stop _ (by omega) (e.half d) (by omega) z
      exact (prior _ (by omega) e.third.2).2 (.inl ⟨by assumption,by omega⟩) z
    obtain ⟨unit,o,ne,four⟩ := (normalize g).2.2 phase
    have e := exact_mul (j := a+1) unit
    have odd := mul_par (a+1) q o
    have mod : 4 ∣ 3^(a+1)*q+u := by
      rw [g.left,← Nat.mul_add]
      exact Nat.dvd_mul_left_of_dvd four _
    obtain ⟨a₁,a₂⟩ := reduced g (by omega) ne
    have stop (m) (l : 3*start u v a ≤ m) (grade : Exact (a+1) m) (two : m%4 = 2) :
        value u v m ≠ 0 :=
      blocked g.steps prior l grade (.inr ⟨by assumption,by have := grade.third.1; omega⟩)
    refine ⟨stop _ (by omega) a₂ (by omega),stop _ (by omega) a₁ (by omega),?_⟩
    intro gate
    rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
    · contradiction
    exact (prior _ (by omega) e.third.2).2 (.inr ⟨by assumption,by omega⟩) z

end IMark.Long.ThirdLayers
