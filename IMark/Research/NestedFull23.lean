import IMark.Research.NestedDigits23
import IMark.Research.NestedGaps23

/-!
# Full numerical delay at the short end of the projected gap

At heap 3x the last zero-status discrepancy has offset 10. A
one-status discrepancy survives to offset 18, then becomes a choice
between values 3 and 2 at offset 24. Offsets 25, 26 and 27 always
carry 0, 0 and 1. Hence full synchronization first occurs after 25
steps at 3x and after 1712028 steps at x.
-/

namespace IMark.Long.Sparse.Nested

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 300000000 in
theorem digits : Digits (3*x) := by
  rw [show 3*x = 10867669440199304520863228663998731185330019320267970883530580938 by decide +kernel]
  exact nestedDigits23% 10867669440199304520863228663998731185330019320267970883530580938

open Facts IMark.Long.Tracks

variable {n : Nat} {f : Nat → Nat}

private theorem lost (hf : Follows 2 3 n f) (i : Nat) :
    f (n+i+3) = 0 ↔ f (n+i) ≠ 0 ∧ f (n+i+1) ≠ 0 ∧ 0 ∉ divValues 2 3 (n+i+3) := by
  rw [zero_iff hf (by omega),show n+i+3-3 = n+i by omega,show n+i+3-2 = n+i+1 by omega]

private theorem firstAt (hf : Follows 2 3 n f) (i : Nat) :
    f (n+i+3) = 1 ↔ f (n+i+3) ≠ 0 ∧ f (n+i) ≠ 1 ∧ f (n+i+1) ≠ 1 ∧
      1 ∉ divValues 2 3 (n+i+3) := by
  rw [first hf (by omega),show n+i+3-3 = n+i by omega,show n+i+3-2 = n+i+1 by omega]

private theorem update (hf : Follows 2 3 n f) (i : Nat) :
    f (n+i+3) = mex (f (n+i) :: f (n+i+1) :: divValues 2 3 (n+i+3)) := by
  rw [hf _ (by omega),show n+i+3-3 = n+i by omega,show n+i+3-2 = n+i+1 by omega]

private theorem early (mod : n%6 = 0) (w : Reads 2 3 (n+3) 11 515)
    (d : Digits n) (hf : Follows 2 3 n f) :
    (f (n+10) = 1 ↔ f (n+2) = 0) ∧ f (n+11) = 0 ∧
      f (n+9) ≠ 1 ∧ f (n+12) ≠ 0 := by
  have g3 : 0 ∈ divValues 2 3 (n+3) :=
    gate_bit (z := true) (i := 0) w (by decide) (by decide) rfl
  have g4 : 0 ∈ divValues 2 3 (n+4) :=
    gate_bit (z := true) (i := 1) w (by decide) (by decide) rfl
  have g6 : 0 ∉ divValues 2 3 (n+6) :=
    gate_bit (z := false) (i := 3) w (by decide) (by decide) rfl
  have g10 : 0 ∉ divValues 2 3 (n+10) :=
    gate_bit (z := false) (i := 7) w (by decide) (by decide) rfl
  have g12 : 0 ∈ divValues 2 3 (n+12) :=
    gate_bit (z := true) (i := 9) w (by decide) (by decide) rfl
  have h3 : f (n+3) ≠ 0 := fun e => ((lost hf 0).mp e).2.2 g3
  have h4 : f (n+4) ≠ 0 := fun e => ((lost hf 1).mp e).2.2 g4
  have h5 : f (n+5) = 0 ↔ f (n+2) ≠ 0 := by
    rw [lost hf 2,no_div (by omega)]
    simp [h3]
  have h6 := (lost hf 3).mpr ⟨h3,h4,g6⟩
  have h7 : f (n+7) = 0 ↔ f (n+2) = 0 := by
    rw [lost hf 4,no_div (by omega)]
    simp [h4,h5]
  have h8 : f (n+8) ≠ 0 := fun e => ((lost hf 5).mp e).2.1 h6
  have h9 : f (n+9) ≠ 0 := fun e => ((lost hf 6).mp e).1 h6
  have m8 : f (n+8) ≠ 1 := fun e => ((firstAt hf 5).mp e).2.2.2 d.eight
  refine ⟨?_,(lost hf 8).mpr ⟨h8,h9,by rw [no_div (by omega)]; simp⟩,
    fun e => ((firstAt hf 6).mp e).2.2.2 d.nine,
    fun e => ((lost hf 9).mp e).2.2 g12⟩
  have z10 : f (n+10) = 0 ↔ f (n+7) ≠ 0 := by
    rw [lost hf 7]
    simp [h8,g10]
  rw [firstAt hf 7]
  constructor
  · intro h
    apply h7.mp
    exact Classical.byContradiction fun ne => h.1 (z10.mpr ne)
  intro h
  exact ⟨fun z => z10.mp z (h7.mpr h),by rw [h7.mpr h]; decide,m8,d.ten⟩

private theorem middle (mod : n%6 = 0) (w : Reads 2 3 (n+3) 11 515)
    (d : Digits n) (hf : Follows 2 3 n f) :
    f (n+17) = 0 ∧ f (n+18) ≠ 0 ∧ (f (n+18) = 1 ↔ f (n+2) ≠ 0) ∧
      f (n+19) = 1 := by
  obtain ⟨m10,h11,m9,h12⟩ := early mod w d hf
  have h13 : f (n+13) ≠ 0 := fun e => ((lost hf 10).mp e).2.1 h11
  have h14 : f (n+14) ≠ 0 := fun e => ((lost hf 11).mp e).1 h11
  have h15 : f (n+15) ≠ 0 := fun e => ((lost hf 12).mp e).2.2 d.fifteen
  have h16 := (lost hf 13).mpr ⟨h13,h14,d.sixteen⟩
  have h17 := (lost hf 14).mpr ⟨h14,h15,by rw [no_div (by omega)]; simp⟩
  have h18 : f (n+18) ≠ 0 := fun e => ((lost hf 15).mp e).2.1 h16
  refine ⟨h17,h18,?_,?_⟩
  · have m12 : f (n+12) = 1 ↔ f (n+10) ≠ 1 := by
      rw [firstAt hf 9]
      simp [h12,m9,d.twelve]
    have m13 : f (n+13) = 1 ↔ f (n+10) ≠ 1 := by
      rw [firstAt hf 10,no_div (by omega)]
      simp [h13,h11]
    have no15 : 1 ∉ divValues 2 3 (n+15) := by rw [singleton d.fifteen (by omega)]; decide
    have m15 : f (n+15) = 1 ↔ f (n+2) = 0 := by
      rw [firstAt hf 12]
      simp [h15,m12,m13,no15,m10]
    rw [firstAt hf 15]
    simp [h18,m15,h16,d.eighteen]
  · rw [update hf 16,h16,h17,no_div (by omega)]
    decide

private theorem value20 (z : Nat) :
    mex [0,z,0] = if z = 1 then 2 else 1 := by
  by_cases h : z = 1
  · rw [h]; decide
  rw [ite_eq_right h]
  have ne : mex [0,z,0] ≠ 0 := by simp [mex_eq_zero_iff]
  by_cases big : 1 < mex [0,z,0]
  · have := mem_of_lt_mex big
    simp [Ne.symm h] at this
  omega

private theorem finish (mod : n%6 = 0) (w : Reads 2 3 (n+3) 11 515)
    (d : Digits n) (hf : Follows 2 3 n f) :
    f (n+24) = (if f (n+2) = 0 then 3 else 2) ∧
      f (n+25) = 0 ∧ f (n+26) = 0 ∧ f (n+27) = 1 := by
  obtain ⟨h17,h18,m18,h19⟩ := middle mod w d hf
  have h20 : f (n+20) = if f (n+2) = 0 then 1 else 2 := by
    rw [update hf 17,h17,singleton d.twenty (by omega),value20]
    by_cases h : f (n+2) = 0 <;> simp [m18,h]
  have h21 := (lost hf 18).mpr ⟨h18,by rw [h19]; decide,d.twentyOne⟩
  have h22 : f (n+22) = if f (n+2) = 0 then 2 else 3 := by
    rw [update hf 19,h19,h20,singleton d.twentyTwo (by omega)]
    split <;> decide
  have h23 : f (n+23) ≠ 0 := fun e => ((lost hf 20).mp e).2.1 h21
  have both : divValues 2 3 (n+24) = [1,1] := by
    simp [divValues,divisions,show 2 ∣ n+24 by omega,show 3 ∣ n+24 by omega,
      show 0 < n+24 by omega,d.half,d.third]
  have h24 : f (n+24) = if f (n+2) = 0 then 3 else 2 := by
    rw [update hf 21,h21,h22,both]
    split <;> decide
  have h25 := (lost hf 22).mpr ⟨by rw [h22]; split <;> decide,h23,by rw [no_div (by omega)]; simp⟩
  have h26 := (lost hf 23).mpr ⟨h23,by rw [h24]; split <;> decide,d.twentySix⟩
  refine ⟨h24,h25,h26,(firstAt hf 24).mpr ⟨?_,by rw [h24]; split <;> decide,by rw [h25]; decide,d.twentySeven⟩⟩
  exact fun z => ((lost hf 24).mp z).2.1 h25

theorem numerical : Numerical 2 3 (3*x) 25 3 2 := by
  have w : Reads 2 3 (3*x+3) 11 515 := by
    rw [show 3*x+3 = tripleStart+2 by decide +kernel]
    exact triple23.left
  have mod : (3*x)%6 = 0 := by decide +kernel
  refine ⟨by decide +kernel,fun _ hf => (finish mod w digits hf).1,?_⟩
  intro f g hf hg
  obtain ⟨_,a,b,c⟩ := finish mod w digits hf
  obtain ⟨_,d,e,h⟩ := finish mod w digits hg
  apply complete (by decide) (by decide) hf hg
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl|rfl|rfl
  · exact a.trans d.symm
  · exact b.trans e.symm
  exact c.trans h.symm

theorem full_pair (c : Nat) :
    (FullBound 2 3 (3*x) c ↔ 25 ≤ c) ∧ (FullBound 2 3 x c ↔ 1712028 ≤ c) :=
  ⟨numerical.exact c,(delays c).2.2⟩

/-- A one-step shift changes the full delay by 3926084, with both
rounded quotient positions unchanged. Exact move legality can change. -/
theorem adjacent (c : Nat) :
    (3*x)/2 = (3*x+1)/2 ∧ (3*x)/3 = (3*x+1)/3 ∧
    (FullBound 2 3 (3*x) c ↔ 25 ≤ c) ∧
    (FullBound 2 3 (3*x+1) c ↔ 3926109 ≤ c) := by
  refine ⟨by decide +kernel,by decide +kernel,numerical.exact c,?_⟩
  rw [show 3*x+1 = tripleStart by decide +kernel]
  exact triple_full_interval23 0 (by decide) c

/-- Compare each of 3926100 consecutive starts with its rounded third.
The zero-offset exception is part of the formula. -/
theorem profile (t : Nat) (ht : t ≤ 3926099) (c : Nat) :
    (FullBound 2 3 (3*x+t) c ↔ (if t = 0 then 25 else 3926110-t) ≤ c) ∧
    (FullBound 2 3 ((3*x+t)/3) c ↔ 1712028-t/3 ≤ c) := by
  constructor
  · by_cases z : t = 0
    · rw [z,ite_eq_left rfl]
      exact numerical.exact c
    have p : 3*x+1 = tripleStart := by decide +kernel
    rw [ite_eq_right z,show 3*x+t = tripleStart+(t-1) by rw [← p]; omega,
      triple_full_interval23 _ (by omega),show 3926109-(t-1) = 3926110-t by omega]
  · have q : (3*x+t)/3 = x+t/3 := by
      rw [Nat.add_comm,Nat.add_mul_div_left _ _ (by decide : 0 < 3),Nat.add_comm]
    rw [q,show x = rayStart+1437480 by decide +kernel,Nat.add_assoc,
      ray_full_interval23 _ (by omega),show 3149508-(1437480+t/3) = 1712028-t/3 by omega]

/-- The two waiting times agree at exactly two adjacent offsets. -/
theorem equal_delays (t : Nat) (ht : t ≤ 3926099) :
    (∀ c, FullBound 2 3 (3*x+t) c ↔ FullBound 2 3 ((3*x+t)/3) c) ↔
      t = 3321122 ∨ t = 3321123 := by
  have test (c : Nat) :
      (FullBound 2 3 (3*x+t) c ↔ FullBound 2 3 ((3*x+t)/3) c) ↔
        ((if t = 0 then 25 else 3926110-t) ≤ c ↔ 1712028-t/3 ≤ c) := by
    rw [(profile t ht c).1,(profile t ht c).2]
  constructor
  · intro h
    have l := (test _).mp (h (1712028-t/3))
    have r := (test _).mp (h (if t = 0 then 25 else 3926110-t))
    by_cases z : t = 0
    · simp [z] at l r
    rw [ite_eq_right z] at l r
    omega
  intro e c
  apply (test _).mpr
  rw [ite_eq_right (by omega : t ≠ 0)]
  omega

end IMark.Long.Sparse.Nested
