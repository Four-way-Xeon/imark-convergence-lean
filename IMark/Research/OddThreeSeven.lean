import IMark.Research.OddDichotomy
import IMark.Research.Sparse

/-!
# All losing heaps of i-Mark({3,7},{2,3})

This pair passes all four arithmetic tests but has no dry window.
The zero predicate depends only on the last decimal digit, the
parity of the exponent of three, divisibility by three, and three
boundary corrections. In particular the even losing heaps are zero
and the progression 6,16,26,....
-/

namespace IMark.Long.OddPulse.ThreeSeven

open Tracks

variable {n : Nat}

def orderThree (n : Nat) : Nat :=
  if 0 < n ∧ 3 ∣ n then orderThree (n/3) + 1 else 0
termination_by n
decreasing_by omega

def Losing (n : Nat) : Prop :=
  n = 0 ∨ n%10 = 6 ∨ (n%10 = 7 ∧ n ≠ 7) ∨
  (n%10 = 1 ∧ (¬ 3 ∣ n ∨ n = 21)) ∨ (n%10 = 5 ∧ orderThree n % 2 = 0)

instance (n : Nat) : Decidable (Losing n) := by unfold Losing; infer_instance

private theorem rule (large : 24 ≤ n) :
    Losing n ↔ ¬ Losing (n-7) ∧ ¬ Losing (n-3) ∧
      (2 ∣ n → ¬ Losing (n/2)) ∧ (3 ∣ n → ¬ Losing (n/3)) := by
  have unit (x : Nat) (r : x%10 = 1 ∨ x%10 = 5) (nd : ¬3 ∣ x) : Losing x := by
    have one : orderThree x = 0 := by rw [orderThree,ite_eq_right (by omega)]
    unfold Losing
    omega
  have small (x : Nat) (h : 8 ≤ x) (r : x%10 = 6 ∨ x%10 = 7) : Losing x := by
    unfold Losing
    omega
  have inv (x : Nat) (h : 0 < x) (z : Losing x) :
      x%10 = 1 ∨ x%10 = 5 ∨ x%10 = 6 ∨ x%10 = 7 := by
    unfold Losing at z
    omega
  have ord (d : 3 ∣ n) : orderThree n = orderThree (n/3)+1 := by
    rw [orderThree,ite_eq_left ⟨by omega,d⟩]
  constructor
  · intro z
    have res := inv n (by omega) z
    refine ⟨fun w => ?_,fun w => ?_,fun e w => ?_,fun d w => ?_⟩
    · have := inv (n-7) (by omega) w
      omega
    · have := inv (n-3) (by omega) w
      omega
    · have := inv (n/2) (by omega) w
      omega
    have := inv (n/3) (by omega) w
    have := ord d
    unfold Losing at z w
    omega
  rintro ⟨l,r,even,third⟩
  by_cases x : n%10 = 1 ∨ n%10 = 5
  · by_cases nd : ¬3 ∣ n
    · exact unit n x nd
    have d : 3 ∣ n := by omega
    have w := third d
    have := ord d
    unfold Losing at w ⊢
    omega
  by_cases y : n%10 = 6 ∨ n%10 = 7
  · exact small n (by omega) y
  exfalso
  have a : ¬ ((n-3)%10 = 6 ∨ (n-3)%10 = 7) := fun h => r (small _ (by omega) h)
  have b : ¬ ((n-7)%10 = 6 ∨ (n-7)%10 = 7) := fun h => l (small _ (by omega) h)
  have two : n%10 = 2 ∨ n%10 = 8 := by omega
  have d : 3 ∣ n-7 := by
    apply Classical.byContradiction
    exact fun h => l (unit _ (by omega) h)
  rcases two with k|k
  · apply even (by omega)
    by_cases e : n/2%10 = 1
    · exact unit _ (.inl e) (by omega)
    exact small _ (by omega) (by omega)
  exact r (unit _ (by omega) (by omega))

private theorem initial (small : n < 24) : value 3 7 n = 0 ↔ Losing n := by
  have bits := Sparse.base_sound (u := 3) (v := 7) (n := 24) (x := 0x230863)
    (by decide) (by decide) (by decide +kernel)
  have ok : ∀ j : Fin 24, (0x230863 : Nat).testBit j.val = true ↔ Losing j.val := by
    decide +kernel
  exact (show (0x230863 : Nat).testBit n = true ↔ value 3 7 n = 0 by
    simpa using bits n small).symm.trans (ok ⟨n,small⟩)

theorem formula (n : Nat) : value 3 7 n = 0 ↔ Losing n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 24
    · exact initial h
    have large : 24 ≤ n := by omega
    rw [real_zero_iff (by decide) (by decide) (by omega),rule large]
    simp only [ne_eq,ih (n-7) (by omega),ih (n-3) (by omega)]
    have div : 0 ∉ divValues 3 7 n ↔
        (2 ∣ n → ¬ Losing (n/2)) ∧ (3 ∣ n → ¬ Losing (n/3)) := by
      rw [← ih (n/2) (by omega),← ih (n/3) (by omega)]
      constructor
      · intro free
        exact ⟨fun e z => free (List.mem_map.mpr ⟨n/2,mem_divisions.mpr
          ⟨2,by decide,by decide,by omega,e,rfl⟩,z⟩),
          fun d z => free (List.mem_map.mpr ⟨n/3,mem_divisions.mpr
          ⟨3,by decide,by decide,by omega,d,rfl⟩,z⟩)⟩
      rintro ⟨he,hd⟩ gate
      rcases gate_cases gate with ⟨e,z⟩|⟨d,z⟩
      · exact he e z
      exact hd d z
    rw [div]

theorem even (e : 2 ∣ n) : value 3 7 n = 0 ↔ n = 0 ∨ n%10 = 6 := by
  rw [formula]
  unfold Losing
  omega

theorem no_dry (L : Nat) : ¬ Dry 3 7 L := by
  intro dry
  let n := 10*((L+3)/10)+6
  exact dry n (by unfold n; omega) (by unfold n; omega) (by unfold n; omega)
    ((even (by unfold n; omega)).mpr (.inr (by unfold n; omega)))

theorem counterexample : Good 3 7 ∧ RecurrentError 3 7 := by
  refine ⟨by decide,recurrent (by constructor <;> decide) ?_⟩
  rintro ⟨_,L,dry⟩
  exact no_dry L dry

end IMark.Long.OddPulse.ThreeSeven
