import IMark.Research.ExactThird
import IMark.Research.SixWavesPointwise

/-!
# Exact zero sequence on multiples of an odd power of three

Let A=3^(j+1), with j even. In the game with steps A and 5A, the
zero labels at A·n equal those at 3n for the game with steps 3
and 15. This holds from n=0, including both subtraction boundaries.
The same projection works for predictions with aligned starts.
-/

namespace IMark.Long.SixWaves

open Tracks ThirdLayers ThirdTail

variable {A j n a : Nat} {f : Nat → Nat}

structure Power (A j : Nat) : Prop where
  eq : A = 3^(j+1)
  even : 2 ∣ j

theorem Power.pos (p : Power A j) : 0 < A := by rw [p.eq]; exact Nat.pow_pos (by decide)
theorem Power.odd (p : Power A j) : A%2 = 1 := by rw [p.eq]; exact pow_odd _
theorem Power.third (p : Power A j) : 3 ∣ A := by
  rw [p.eq,Nat.pow_succ']
  exact Nat.dvd_mul_right _ _

theorem Power.cone (p : Power A j) : Cone A (5*A) := by
  have := p.pos
  have := p.third
  exact ⟨p.pos,by omega,p.odd,by omega,p.third,by omega⟩

theorem Power.two (p : Power A j) : 2 ∣ A*n ↔ 2 ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,p.odd]
  omega

def Scaled (A n : Nat) := value A (5*A) (A*n) = 0

private theorem last (p : Power A j) (unit : ¬3 ∣ n) :
    value A (5*A) (A*n/3) = 0 ↔ ¬2 ∣ n := by
  have e : Exact j (A*n/3) := by
    rw [p.eq,Nat.pow_succ',Nat.mul_assoc,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact exact_mul unit
  rw [ExactThird.penultimate p.cone p.eq (by rw [← p.eq]; exact Nat.dvd_mul_left _ 5)
    p.even e]
  have := p.two (n := n)
  have d := Nat.dvd_mul_right_of_dvd p.third n
  omega

private theorem noGate (p : Power A j) (pos : 0 < n) :
    0 ∉ divValues A (5*A) (A*n) ↔
      (2 ∣ n → ¬Scaled A (n/2)) ∧ (3 ∣ n → ¬Scaled A (n/3)) ∧
      (¬3 ∣ n → 2 ∣ n) := by
  have size := Nat.mul_pos p.pos pos
  have div := Nat.dvd_mul_right_of_dvd p.third n
  constructor
  · intro no
    have unit : value A (5*A) (A*n/3) ≠ 0 := fun z =>
      no (List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by decide,by decide,size,div,rfl⟩,z⟩)
    refine ⟨?_,?_,?_⟩
    · intro e z
      exact no (List.mem_map.mpr ⟨A*(n/2),mem_divisions.mpr
        ⟨2,by decide,by decide,size,p.two.mpr e,Nat.mul_div_assoc _ e⟩,z⟩)
    · intro e z
      exact unit (by rw [Nat.mul_div_assoc _ e]; exact z)
    exact fun h => Classical.byContradiction fun d => unit ((last p h).mpr d)
  rintro ⟨half,third,other⟩ gate
  rcases gate_cases gate with ⟨e,z⟩|⟨e,z⟩
  · have d := p.two.mp e
    exact half d (by unfold Scaled; rwa [Nat.mul_div_assoc _ d] at z)
  by_cases d : 3 ∣ n
  · exact third d (by unfold Scaled; rwa [Nat.mul_div_assoc _ d] at z)
  exact (last p d).mp z (other d)

private theorem scaled_rule (p : Power A j) (pos : 0 < n) :
    Scaled A n ↔ (5 ≤ n → ¬Scaled A (n-5)) ∧ ¬Scaled A (n-1) ∧
      0 ∉ divValues A (5*A) (A*n) := by
  have a := p.pos
  have x : A ≤ A*n := Nat.le_mul_of_pos_right _ pos
  have big : 5*A ≤ A*n ↔ 5 ≤ n := by rw [Nat.mul_comm 5,Nat.mul_le_mul_left_iff a]
  have l : A*(n-1) = A*n-A := by rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  have r : A*(n-5) = A*n-5*A := by rw [Nat.mul_sub_left_distrib,Nat.mul_comm A 5]
  unfold Scaled divValues
  rw [value_eq A (5*A) (A*n),mex_eq_zero_iff,l,r]
  by_cases e : 5 ≤ n <;> simp [moves,IMark.moves,x,a,big,e,show 0 < 5*A by omega,eq_comm]

private theorem origin (u : Nat) : Scaled u 0 := by
  unfold Scaled
  rw [Nat.mul_zero,value_eq,mex_eq_zero_iff]
  have h (m : Nat) : ¬ (0 < m ∧ m = 0) := by omega
  simp [moves,IMark.moves,divisions,h]
  omega

private theorem one : Power 3 0 := ⟨rfl,by decide⟩

theorem Power.zeros (p : Power A j) (n : Nat) : Scaled A n ↔ Z n := by
  change Scaled A n ↔ Scaled 3 n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases pos : 0 < n
    · rw [scaled_rule p pos,scaled_rule one pos,noGate p pos,noGate one pos,
        ih (n-1) (by omega),ih (n-5) (by omega),ih (n/2) (by omega),ih (n/3) (by omega)]
    rw [show n=0 by omega]
    exact iff_of_true (origin A) (origin 3)

theorem Power.gate (p : Power A j) (pos : 0 < n) :
    0 ∉ divValues A (5*A) (A*n) ↔
      value 3 15 n ≠ 0 ∧ (2 ∣ n → ¬ Z (n/2)) := by
  rw [noGate p pos,p.zeros,p.zeros]
  by_cases e : 3 ∣ n
  · have eq : value 3 15 n = 0 ↔ Z (n/3) := by
      unfold Z
      rw [show 3*(n/3)=n by omega]
    simp [e,ne_eq,eq,and_comm]
  have h := Planes.Triple.parity (v := 15) (by decide) (by decide) (by decide) e
  simp [e,ne_eq,h,and_comm]

theorem Power.update (p : Power A j) (hf : Follows A (5*A) a f) (late : a+5*A ≤ A*n) :
    f (A*n) = 0 ↔ f (A*(n-1)) ≠ 0 ∧ f (A*(n-5)) ≠ 0 ∧
      value 3 15 n ≠ 0 ∧ (2 ∣ n → ¬ Z (n/2)) := by
  have pos : 0 < n := by
    by_cases e : n=0
    · rw [e,Nat.mul_zero] at late
      have := p.pos
      omega
    omega
  rw [zero_iff hf late,p.gate pos,Nat.mul_sub_left_distrib,Nat.mul_one,
    Nat.mul_sub_left_distrib,Nat.mul_comm A 5]
  exact and_left_comm

end IMark.Long.SixWaves
