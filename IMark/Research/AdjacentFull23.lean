import IMark.Research.AdjacentDigits23
import IMark.Research.SparseRange23

/-!
# A second exact adjacent jump in the second starred game

At the heap just before rayStart the last numerical discrepancy is
at offset 15. Here it is a choice between values 4 and 3. The value 2
at the third quotient of that position fixes the next three outputs.
-/

namespace IMark.Long.Sparse.Adjacent23

open Facts IMark.Long.Tracks

def start := rayStart-1

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem digits : Digits start := by
  rw [show start = 3622556480066434840287742887999577061776673106755990294508756165 by decide +kernel]
  exact adjacentDigits23% 3622556480066434840287742887999577061776673106755990294508756165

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

private theorem next_ne (i : Nat) (h : 3 ≤ i) (e : value 2 3 i = 2) :
    value 2 3 (i+2) ≠ 2 :=
  Facts.follower 2 3 (i+2) 2 i (by apply decide_eq_true; omega) e

private theorem mex_at {xs : List Nat} {k : Nat} (below : ∀ j, j < k → j ∈ xs)
    (skip : k ∉ xs) : mex xs = k := by
  by_cases lo : mex xs < k
  · exact False.elim (mex_not_mem _ (below _ lo))
  by_cases hi : k < mex xs
  · exact False.elim (skip (mem_of_lt_mex hi))
  omega

/-- The denominator-three values force a two at the decisive division. -/
theorem third {m : Nat} (hm : m%36 = 21) (d : Digits m) :
    value 2 3 ((m+15)/3) = 2 := by
  have real := real_follows (by decide : 0 < 2) (by decide : 2 < 3) 0
  have a : value 2 3 (m/3) = 2 := by
    rw [real _ (by omega),d.thirdBack,d.thirdPrev,no_div (by omega)]
    decide
  have b : value 2 3 (m/6+1) = 2 := by
    have gate : 1 ∈ divValues 2 3 (m/6+1) :=
      openGate 2 3 _ 1 2 (by apply decide_eq_true; omega)
        (by rw [show (m/6+1)/2 = m/12+1 by omega]; exact d.twelfth)
    rw [real _ (by omega),show m/6+1-3 = m/6-2 by omega,show m/6+1-2 = m/6-1 by omega,
      d.sixthBack,d.sixthPrev,singleton gate (by omega)]
    decide
  have h := next_ne _ (by omega) a
  have h' := next_ne _ (by omega) b
  have gate : divValues 2 3 (m/3+5) = [value 2 3 (m/6+3),1] := by
    simp [divValues,divisions,show 2 ∣ m/3+5 by omega,show 3 ∣ m/3+5 by omega,
      show 0 < m/3+5 by omega,show (m/3+5)/2 = m/6+3 by omega,
      show (m/3+5)/3 = m/9+2 by omega,d.ninth]
  rw [show (m+15)/3 = m/3+5 by omega,real _ (by omega),
    show m/3+5-3 = m/3+2 by omega,show m/3+5-2 = m/3+3 by omega,d.thirdNext,gate]
  apply mex_at
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl|rfl <;> simp
  simp [Ne.symm h,Ne.symm h']

private theorem early (mod : n%6 = 3) (w : Reads 2 3 (n+3) 11 1601)
    (d : Digits n) (hf : Follows 2 3 n f) :
    (f (n+2) = 0 → f (n+9) = 1) ∧
    f (n+10) = (if f (n+2) = 0 then 2 else 0) ∧ f (n+11) = 0 := by
  have g3 : 0 ∈ divValues 2 3 (n+3) :=
    gate_bit (z := true) (i := 0) w (by decide) (by decide) rfl
  have g6 : 0 ∉ divValues 2 3 (n+6) :=
    gate_bit (z := false) (i := 3) w (by decide) (by decide) rfl
  have g9 : 0 ∈ divValues 2 3 (n+9) :=
    gate_bit (z := true) (i := 6) w (by decide) (by decide) rfl
  have g11 : 0 ∉ divValues 2 3 (n+11) :=
    gate_bit (z := false) (i := 8) w (by decide) (by decide) rfl
  have h3 : f (n+3) ≠ 0 := fun e => ((lost hf 0).mp e).2.2 g3
  have h4 (z : f (n+2) = 0) : f (n+4) ≠ 0 := fun e => ((lost hf 1).mp e).2.1 z
  have h5 : f (n+5) = 0 ↔ f (n+2) ≠ 0 := by
    rw [lost hf 2,singleton d.five (by omega)]
    simp [h3]
  have h6 (z : f (n+2) = 0) := (lost hf 3).mpr ⟨h3,h4 z,g6⟩
  have h7 : f (n+7) = 0 ↔ f (n+2) = 0 := by
    rw [lost hf 4,singleton d.seven (by omega)]
    simp [h5]
    exact h4
  have h8 : f (n+8) ≠ 0 := by
    intro e
    obtain ⟨a,b,_⟩ := (lost hf 5).mp e
    by_cases z : f (n+2) = 0
    · exact b (h6 z)
    exact a (h5.mpr z)
  have h9 : f (n+9) ≠ 0 := fun e => ((lost hf 6).mp e).2.2 g9
  refine ⟨fun z => (firstAt hf 6).mpr ⟨h9,by rw [h6 z]; decide,by rw [h7.mpr z]; decide,d.nine⟩,
    ?_,(lost hf 8).mpr ⟨h8,h9,g11⟩⟩
  by_cases z : f (n+2) = 0
  · have m8 : f (n+8) = 1 := (firstAt hf 5).mpr
      ⟨h8,fun e => ((firstAt hf 2).mp e).2.2.2 d.five,by rw [h6 z]; decide,
        by rw [no_div (by omega)]; simp⟩
    rw [ite_eq_left z,update hf 7,h7.mpr z,m8,no_div (by omega)]
    decide
  rw [ite_eq_right z]
  exact (lost hf 7).mpr ⟨fun h => z (h7.mp h),h8,by rw [no_div (by omega)]; simp⟩

private theorem finish (mod : n%36 = 21) (w : Reads 2 3 (n+3) 11 1601)
    (d : Digits n) (hf : Follows 2 3 n f) :
    f (n+15) = (if f (n+2) = 0 then 4 else 3) ∧
      f (n+16) = 0 ∧ f (n+17) = 0 ∧ f (n+18) = 2 := by
  obtain ⟨m9,h10,h11⟩ := early (by omega) w d hf
  have g12 : 0 ∈ divValues 2 3 (n+12) :=
    gate_bit (z := true) (i := 9) w (by decide) (by decide) rfl
  have g13 : 0 ∈ divValues 2 3 (n+13) :=
    gate_bit (z := true) (i := 10) w (by decide) (by decide) rfl
  have h12 : f (n+12) = 3 ↔ f (n+2) = 0 := by
    rw [update hf 9,singleton g12 (by omega),h10]
    by_cases z : f (n+2) = 0
    · rw [m9 z,ite_eq_left z,iff_true_intro z]
      decide
    rw [ite_eq_right z,iff_false_intro z,iff_false]
    intro e
    have a := mem_of_lt_mex (show 1 < mex [f (n+9),0,0] by omega)
    have b := mem_of_lt_mex (show 2 < mex [f (n+9),0,0] by omega)
    simp at a b
    omega
  have h13 : f (n+13) = 1 := by
    rw [update hf 10,singleton g13 (by omega),h10,h11]
    split <;> decide
  have h14 : f (n+14) ≠ 0 := fun e => ((lost hf 11).mp e).1 h11
  have gate : divValues 2 3 (n+15) = [0,2] := by
    simp [divValues,divisions,show 2 ∣ n+15 by omega,show 3 ∣ n+15 by omega,
      show 0 < n+15 by omega,d.half,third mod d]
  have h15 : f (n+15) = if f (n+2) = 0 then 4 else 3 := by
    rw [update hf 12,h13,gate]
    by_cases z : f (n+2) = 0
    · rw [ite_eq_left z,h12.mpr z]
      decide
    rw [ite_eq_right z]
    apply mex_at
    · intro j hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl|rfl|rfl <;> simp
    simp [Ne.symm (mt h12.mp z)]
  have h16 := (lost hf 13).mpr ⟨by rw [h13]; decide,h14,by rw [no_div (by omega)]; simp⟩
  have h17 := (lost hf 14).mpr ⟨h14,by rw [h15]; split <;> decide,
    by rw [singleton d.seventeen (by omega)]; decide⟩
  refine ⟨h15,h16,h17,?_⟩
  rw [update hf 15,h15,h16,singleton d.eighteen (by omega)]
  split <;> decide

theorem numerical : Numerical 2 3 start 16 4 3 := by
  have w : Reads 2 3 (start+3) 11 1601 := by
    rw [show start+3 = rayStart+2 by decide +kernel]
    exact ray23.left
  have mod : start%36 = 21 := by decide +kernel
  refine ⟨by decide +kernel,fun _ hf => (finish mod w digits hf).1,?_⟩
  intro f g hf hg
  obtain ⟨_,a,b,c⟩ := finish mod w digits hf
  obtain ⟨_,a',b',c'⟩ := finish mod w digits hg
  apply complete (by decide) (by decide) hf hg
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl|rfl|rfl
  · exact a.trans a'.symm
  · exact b.trans b'.symm
  exact c.trans c'.symm

theorem adjacent (c : Nat) :
    (FullBound 2 3 start c ↔ 16 ≤ c) ∧ (FullBound 2 3 (start+1) c ↔ 3149508 ≤ c) := by
  rw [show start+1 = rayStart by decide +kernel]
  exact ⟨numerical.exact c,ray_exact_full23 c⟩

end IMark.Long.Sparse.Adjacent23
