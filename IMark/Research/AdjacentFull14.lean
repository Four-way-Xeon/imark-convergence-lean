import IMark.Research.AdjacentDigits14
import IMark.Research.SparseRay14Results
import IMark.Research.SparseRange14

/-!
# An adjacent numerical jump for the first starred game

The last output discrepancy immediately before rayStart14 is at
offset 25. It is decided by whether the value at offset 6 is one.
Two legal seeds realize the two possibilities, and the next four
values are forced to be 0,2,0,1.
-/

namespace IMark.Long.Sparse.Adjacent14

open Facts IMark.Long.Tracks

def start := rayStart14-1

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem digits : Digits start := by
  rw [show start = 769837653199718350604600053158026987 by decide +kernel]
  exact adjacentDigits14% 769837653199718350604600053158026987

variable {n : Nat} {f : Nat → Nat}

private theorem lost (hf : Follows 1 4 n f) (i : Nat) :
    f (n+i+4) = 0 ↔ f (n+i) ≠ 0 ∧ f (n+i+3) ≠ 0 ∧ 0 ∉ divValues 1 4 (n+i+4) := by
  rw [zero_iff hf (by omega),show n+i+4-4 = n+i by omega,show n+i+4-1 = n+i+3 by omega]

private theorem firstAt (hf : Follows 1 4 n f) (i : Nat) :
    f (n+i+4) = 1 ↔ f (n+i+4) ≠ 0 ∧ f (n+i) ≠ 1 ∧ f (n+i+3) ≠ 1 ∧
      1 ∉ divValues 1 4 (n+i+4) := by
  rw [first hf (by omega),show n+i+4-4 = n+i by omega,show n+i+4-1 = n+i+3 by omega]

private theorem update (hf : Follows 1 4 n f) (i : Nat) :
    f (n+i+4) = mex (f (n+i) :: f (n+i+3) :: divValues 1 4 (n+i+4)) := by
  rw [hf _ (by omega),show n+i+4-4 = n+i by omega,show n+i+4-1 = n+i+3 by omega]

private theorem at_four (w : Reads 1 4 (n+4) 7 73) (hf : Follows 1 4 n f) :
    f (n+4) ≠ 0 := by
  have g : 0 ∈ divValues 1 4 (n+4) :=
    gate_bit (z := true) (i := 0) w (by decide) (by decide) rfl
  exact fun e => ((lost hf 0).mp e).2.2 g

private theorem early (mod : n%6 = 5) (w : Reads 1 4 (n+4) 7 73)
    (d : Digits n) (hf : Follows 1 4 n f) :
    f (n+11) ≠ 0 ∧ (f (n+12) = 1 ↔ f (n+6) ≠ 1) ∧
      f (n+13) = 0 ∧ f (n+14) ≠ 0 := by
  have g7 : 0 ∈ divValues 1 4 (n+7) :=
    gate_bit (z := true) (i := 3) w (by decide) (by decide) rfl
  have g10 : 0 ∈ divValues 1 4 (n+10) :=
    gate_bit (z := true) (i := 6) w (by decide) (by decide) rfl
  have h7 : f (n+7) ≠ 0 := fun e => ((lost hf 3).mp e).2.2 g7
  have h8 : f (n+8) = 0 :=
    (lost hf 4).mpr ⟨at_four w hf,h7,by rw [no_div (by omega)]; simp⟩
  have h9 : f (n+9) ≠ 0 := fun e => ((lost hf 5).mp e).2.1 h8
  have m9 : f (n+9) ≠ 1 := fun e => ((firstAt hf 5).mp e).2.2.2 d.nine
  have h10 : f (n+10) ≠ 0 := fun e => ((lost hf 6).mp e).2.2 g10
  have h11 : f (n+11) ≠ 0 := fun e => ((lost hf 7).mp e).2.2 d.eleven
  have h12 : f (n+12) ≠ 0 := fun e => ((lost hf 8).mp e).1 h8
  have h13 := (lost hf 9).mpr ⟨h9,h12,d.thirteen⟩
  refine ⟨h11,?_,h13,fun e => ((lost hf 10).mp e).2.1 h13⟩
  have m10 : f (n+10) = 1 ↔ f (n+6) ≠ 1 := by
    rw [firstAt hf 6,singleton g10 (by omega)]
    simp [h10,m9]
  have m11 : f (n+11) = 1 ↔ f (n+6) = 1 := by
    rw [firstAt hf 7,singleton d.eleven (by omega)]
    simp [h11,m10]
    exact fun e p => ((firstAt hf 3).mp p).2.2.1 e
  rw [firstAt hf 8,no_div (by omega)]
  simp [h12,h8,m11]

private theorem middle (mod : n%6 = 5) (w : Reads 1 4 (n+4) 7 73)
    (d : Digits n) (hf : Follows 1 4 n f) :
    (f (n+17) = 1 ↔ f (n+6) ≠ 1) ∧ f (n+18) = 0 ∧
      f (n+19) = 1 ∧ f (n+20) = 0 := by
  obtain ⟨h11,m12,h13,h14⟩ := early mod w d hf
  have h15 := (lost hf 11).mpr ⟨h11,h14,d.fifteen⟩
  have h16 : f (n+16) ≠ 0 := fun e => ((lost hf 12).mp e).2.1 h15
  have h17 : f (n+17) ≠ 0 := fun e => ((lost hf 13).mp e).1 h13
  have h18 := (lost hf 14).mpr ⟨h14,h17,by rw [no_div (by omega)]; simp⟩
  have h19 : f (n+19) ≠ 0 := fun e => ((lost hf 15).mp e).1 h15
  refine ⟨?_,h18,?_,(lost hf 16).mpr ⟨h16,h19,by rw [no_div (by omega)]; simp⟩⟩
  · have m16 : f (n+16) = 1 ↔ f (n+6) = 1 := by
      rw [firstAt hf 12]
      simp [h16,m12,h15,d.sixteen]
    rw [firstAt hf 13]
    simp [h17,h13,m16,d.seventeen]
  · exact (firstAt hf 15).mpr ⟨h19,by rw [h15]; decide,by rw [h18]; decide,d.nineteen⟩

private theorem value21 (z : Nat) :
    mex [z,0,0] = if z = 1 then 2 else 1 := by
  by_cases h : z = 1
  · rw [h]; decide
  rw [ite_eq_right h]
  have ne : mex [z,0,0] ≠ 0 := by simp [mex_eq_zero_iff]
  by_cases big : 1 < mex [z,0,0]
  · have := mem_of_lt_mex big
    simp [Ne.symm h] at this
  omega

private theorem finish (mod : n%6 = 5) (w : Reads 1 4 (n+4) 7 73)
    (d : Digits n) (hf : Follows 1 4 n f) :
    f (n+25) = (if f (n+6) = 1 then 2 else 3) ∧
      f (n+26) = 0 ∧ f (n+27) = 2 ∧ f (n+28) = 0 ∧ f (n+29) = 1 := by
  obtain ⟨m17,h18,h19,h20⟩ := middle mod w d hf
  have h21 : f (n+21) = if f (n+6) = 1 then 1 else 2 := by
    rw [update hf 17,h20,singleton d.twentyOne (by omega),value21]
    by_cases h : f (n+6) = 1 <;> simp [m17,h]
  have h22 : f (n+22) ≠ 0 := fun e => ((lost hf 18).mp e).1 h18
  have h23 := (lost hf 19).mpr ⟨by rw [h19]; decide,h22,d.twentyThree⟩
  have h24 : f (n+24) = 1 := by
    rw [update hf 20,h20,h23,no_div (by omega)]
    decide
  have both : divValues 1 4 (n+25) = [0,0] := by
    simp [divValues,divisions,show 2 ∣ n+25 by omega,show 3 ∣ n+25 by omega,
      show 0 < n+25 by omega,d.half,d.third]
  have h25 : f (n+25) = if f (n+6) = 1 then 2 else 3 := by
    rw [update hf 21,h21,h24,both]
    split <;> decide
  have h26 := (lost hf 22).mpr ⟨h22,by rw [h25]; split <;> decide,
    by rw [no_div (by omega)]; simp⟩
  have h27 : f (n+27) = 2 := by
    rw [update hf 23,h23,h26,singleton d.twentySeven (by omega)]
    decide
  have h28 := (lost hf 24).mpr ⟨by rw [h24]; decide,by rw [h27]; decide,d.twentyEight⟩
  refine ⟨h25,h26,h27,h28,(firstAt hf 25).mpr ⟨?_,by rw [h25]; split <;> decide,
    by rw [h28]; decide,d.twentyNine⟩⟩
  exact fun z => ((lost hf 25).mp z).2.1 h28

private theorem mod_start : start%6 = 5 := by decide +kernel

private theorem window : Reads 1 4 (start+4) 7 73 := by
  rw [show start+4 = rayStart14+3 by decide +kernel]
  exact ray14.left

theorem last (hf : Follows 1 4 start f) :
    f (start+25) = if f (start+6) = 1 then 2 else 3 :=
  (finish mod_start window digits hf).1

private theorem six (hf : Follows 1 4 start f) (one : f (start+1) ≠ 0) :
    f (start+6) = mex [f (start+2),0] := by
  have mod := mod_start
  have g5 : 0 ∉ divValues 1 4 (start+5) :=
    gate_bit (z := false) (i := 1) window (by decide) (by decide) rfl
  have h5 := (lost hf 1).mpr ⟨one,at_four window hf,g5⟩
  rw [update hf 2,h5,no_div (by omega)]

theorem exact (c : Nat) : FullBound 1 4 start c ↔ 26 ≤ c := by
  constructor
  · intro bound
    by_cases le : 26 ≤ c
    · exact le
    have big : 4 ≤ start := by decide +kernel
    have a := trial_legal (by decide : 0 < 1) (by decide : 1 < 4) big 4
    have b := trial_legal (by decide : 0 < 1) (by decide : 1 < 4) big 0
    have seed (k i : Nat) (hi : i < 4) :
        trial 1 4 start k (start+i) = if k.testBit i then 0 else 1 := by
      rw [trial,ite_eq_right (by omega),Nat.add_sub_cancel_left]
    have p := six a.1 (by rw [seed _ _ (by decide)]; decide)
    have q := six b.1 (by rw [seed _ _ (by decide)]; decide)
    rw [seed _ 2 (by decide)] at p q
    have bad := bound _ _ a b (start+25) (by omega)
    rw [last a.1,last b.1,p,q] at bad
    change 2 = 3 at bad
    contradiction
  intro le f g hf hg
  obtain ⟨_,a,b,e,p⟩ := finish mod_start window digits hf.1
  obtain ⟨_,a',b',e',p'⟩ := finish mod_start window digits hg.1
  intro m hm
  refine complete (n := 26) (by decide) (by decide) hf.1 hg.1 ?_ m (by omega)
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl|rfl|rfl|rfl
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  · exact e.trans e'.symm
  exact p.trans p'.symm

theorem adjacent (c : Nat) :
    (FullBound 1 4 start c ↔ 26 ≤ c) ∧ (FullBound 1 4 (start+1) c ↔ 3694354 ≤ c) := by
  rw [show start+1 = rayStart14 by decide +kernel]
  exact ⟨exact c,ray_exact_full14 c⟩

end IMark.Long.Sparse.Adjacent14
