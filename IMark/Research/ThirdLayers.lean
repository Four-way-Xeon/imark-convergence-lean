import IMark.Research.ThirdWeight

/-!
# Alternating outcome constraints below a common power of three

At exact three-adic order j, the subtraction moves preserve the
order as long as both steps are divisible by 3^(j+1). On even
layers every late odd heap is losing and every late even heap
is winning. On odd layers every late odd heap is winning, and
heaps congruent to two modulo four are losing.
-/

namespace IMark.Long.ThirdLayers

open Tracks ThirdResidues

variable {u v j n m p : Nat}

def Exact (j n : Nat) : Prop := 3^j ∣ n ∧ ¬3^(j+1) ∣ n

theorem pow_odd (j : Nat) : 3^j%2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem Exact.sub (h : Exact j n) (step : 3^(j+1) ∣ p) (le : p ≤ n) :
    Exact j (n-p) := by
  have d := Nat.dvd_trans (Nat.pow_dvd_pow 3 (show j ≤ j+1 by omega)) step
  exact ⟨(Nat.dvd_sub_iff_left le d).mpr h.1,
    fun e => h.2 ((Nat.dvd_sub_iff_left le step).mp e)⟩

theorem Exact.third (h : Exact (j+1) n) : 3 ∣ n ∧ Exact j (n/3) := by
  have low := h.1
  have high := h.2
  rw [Nat.pow_succ'] at low high
  have d := Nat.dvd_trans (Nat.dvd_mul_right 3 _) low
  exact ⟨d,(Nat.dvd_div_iff_mul_dvd d).mpr low,
    fun e => high ((Nat.dvd_div_iff_mul_dvd d).mp e)⟩

theorem Exact.half (h : Exact j n) (e : 2 ∣ n) : Exact j (n/2) := by
  obtain ⟨q,eq⟩ := h.1
  have even : 2 ∣ q := by
    rw [eq,Nat.dvd_iff_mod_eq_zero,Nat.mul_mod,pow_odd] at e
    omega
  refine ⟨(Nat.dvd_div_iff_mul_dvd e).mpr ?_,?_⟩
  · rw [eq,Nat.mul_comm 2]
    exact Nat.mul_dvd_mul (Nat.dvd_refl _) even
  intro a
  exact h.2 (Nat.dvd_trans (Nat.dvd_mul_left _ 2) ((Nat.dvd_div_iff_mul_dvd e).mp a))

theorem exact_mul (d : ¬3 ∣ n) : Exact j (3^j*n) := by
  refine ⟨Nat.dvd_mul_right _ _,?_⟩
  rw [Nat.pow_succ,Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by decide))]
  exact d

def start (u v j : Nat) := 6^j * cutoff u v

theorem big (g : Same u v) : 5*v ≤ start u v j := by
  have := g.lt
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) g.pos))
    (Nat.le_mul_of_pos_left (cutoff u v) (Nat.pow_pos (by decide)))

theorem next (u v j : Nat) : start u v (j+1) = 6*start u v j := by
  unfold start
  rw [Nat.pow_succ',Nat.mul_assoc]

def On (j n : Nat) : Prop :=
  (2 ∣ j ∧ ¬2 ∣ n) ∨ (¬2 ∣ j ∧ 2 ∣ n ∧ ¬4 ∣ n)

def Off (j n : Nat) : Prop :=
  (2 ∣ j ∧ 2 ∣ n) ∨ (¬2 ∣ j ∧ ¬2 ∣ n)

def Labels (u v j : Nat) : Prop :=
  ∀ n, start u v j ≤ n → Exact j n →
    (On j n → value u v n = 0) ∧ (Off j n → value u v n ≠ 0)

theorem block (g : Same u v) (h : Labels u v j) (hn : 3*start u v j ≤ n)
    (e : Exact (j+1) n) (on : On j (n/3)) : 0 ∈ divValues u v n := by
  have := big (j := j) g
  have := g.pos
  have := g.lt
  exact List.mem_map.mpr ⟨n/3,mem_divisions.mpr
    ⟨3,by decide,by decide,by omega,e.third.1,rfl⟩,
    (h _ (by omega) e.third.2).1 on⟩

theorem blocked (g : Same u v) (h : Labels u v j) (hn : 3*start u v j ≤ n)
    (e : Exact (j+1) n) (on : On j (n/3)) : value u v n ≠ 0 := by
  have := big (j := j) g
  exact fun z => ((real_zero_iff g.pos g.lt (by omega)).mp z).2.2 (block g h hn e on)

private theorem odd_layer (g : Same u v) (lu : 3^(j+2) ∣ u) (lv : 3^(j+2) ∣ v)
    (prev : Labels u v j) (par : 2 ∣ j) : Labels u v (j+1) := by
  have ⟨hu,hv,ou,ov,_,_⟩ := g
  have sz := big (j := j) g
  have win (m : Nat) (large : 3*start u v j ≤ m) (grade : Exact (j+1) m)
      (odd : ¬2 ∣ m) : value u v m ≠ 0 :=
    blocked g prev large grade (.inl ⟨par,by have := grade.third.1; omega⟩)
  intro n hn e
  rw [next] at hn
  constructor
  · intro on
    unfold On at on
    apply (real_zero_iff hu hv (by omega)).mpr
    refine ⟨win _ (by omega) (e.sub lv (by omega)) (by omega),
      win _ (by omega) (e.sub lu (by omega)) (by omega),?_⟩
    intro gate
    rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
    · exact win _ (by omega) (e.half d) (by omega) z
    exact (prev _ (by omega) e.third.2).2 (.inl ⟨par,by omega⟩) z
  intro off
  unfold Off at off
  exact win _ (by omega) e (by omega)

private theorem even_layer (g : Same u v) (lu : 3^(j+2) ∣ u) (lv : 3^(j+2) ∣ v)
    (prev : Labels u v j) (par : ¬2 ∣ j) : Labels u v (j+1) := by
  have ⟨hu,hv,ou,ov,_,_⟩ := g
  have sz := big (j := j) g
  let T := 3*start u v j
  have cut (m : Nat) (large : T ≤ m) (grade : Exact (j+1) m)
      (two : 2 ∣ m) (four : ¬4 ∣ m) : value u v m ≠ 0 :=
    blocked g prev large grade (.inr ⟨par,by have := grade.third.1; omega⟩)
  have lose (m : Nat) (large : T+v ≤ m) (grade : Exact (j+1) m)
      (odd : ¬2 ∣ m) (r : value u v (m-v) ≠ 0) (l : value u v (m-u) ≠ 0) :
      value u v m = 0 := by
    apply (real_zero_iff hu hv (by omega)).mpr
    refine ⟨r,l,?_⟩
    intro gate
    rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
    · contradiction
    exact (prev _ (by unfold T at large; omega) grade.third.2).2 (.inr ⟨par,by omega⟩) z
  have win (m : Nat) (large : T+2*v ≤ m) (grade : Exact (j+1) m)
      (even : 2 ∣ m) : value u v m ≠ 0 := by
    by_cases four : 4 ∣ m
    · have child := grade.sub lu (by omega)
      have z := lose (m-u) (by omega) child (by omega)
        (cut _ (by omega) (child.sub lv (by omega)) (by omega) (by omega))
        (cut _ (by omega) (child.sub lu (by omega)) (by omega) (by omega))
      exact fun w => sub_u_ne hu (by omega) w z
    exact cut _ (by omega) grade even four
  intro n hn e
  rw [next] at hn
  have late : T+3*v ≤ n := by unfold T; omega
  constructor
  · intro on
    unfold On at on
    exact lose _ (by omega) e (by omega)
      (win _ (by omega) (e.sub lv (by omega)) (by omega))
      (win _ (by omega) (e.sub lu (by omega)) (by omega))
  intro off
  unfold Off at off
  exact win _ (by omega) e (by omega)

theorem layers (g : Same u v) (lu : 3^(j+1) ∣ u) (lv : 3^(j+1) ∣ v) : Labels u v j := by
  induction j with
  | zero =>
    intro n hn e
    have unit : ¬3 ∣ n := by simpa using e.2
    have p := parity g (n := n) (by simpa [start] using hn) unit
    unfold On Off
    exact ⟨fun h => p.mpr (by omega),fun h z => by have := p.mp z; omega⟩
  | succ j ih =>
    have down := Nat.pow_dvd_pow 3 (show j+1 ≤ j+2 by omega)
    have prev := ih (Nat.dvd_trans down lu) (Nat.dvd_trans down lv)
    by_cases p : 2 ∣ j
    · exact odd_layer g lu lv prev p
    exact even_layer g lu lv prev p

end IMark.Long.ThirdLayers
