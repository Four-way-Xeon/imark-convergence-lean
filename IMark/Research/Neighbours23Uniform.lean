import IMark.Research.Neighbours23Automatic
import IMark.Research.Sparse
import IMark.Research.Transfer23

/-!
# Deep right patches and an automatic outcome imply a uniform bound

At offsets 16 and 17 on the third multiple and 11 on the second
multiple, the copies of the opening have value zero. They block
three consecutive heaps, so the binary histories synchronize.
The established transfer to higher values finishes the argument.
Only the outcome sequence is assumed automatic.
-/

namespace IMark.Long.Neighbours23

open Complexity

variable {b N x C : Nat} {f : Nat → Nat}

private theorem initial_zeros : Z 11 ∧ Z 16 ∧ Z 17 := by
  have start := Sparse.base_sound (u := 2) (v := 3) (n := 18) (x := 0x30863)
    (by decide) (by decide) (by decide +kernel)
  exact ⟨(start 11 (by decide)).mp (by decide +kernel),
    (start 16 (by decide)).mp (by decide +kernel),
    (start 17 (by decide)).mp (by decide +kernel)⟩

private theorem shut (d : Nat) (hd : d = 2 ∨ d = 3) (hx : 0 < x) (z : Z x) :
    Rank.block 2 3 0 (d*x) = true := by
  rw [Rank.block,decide_eq_true_eq]
  right
  have div : x ∈ divisions [2,3] (d*x) := mem_divisions.mpr
    ⟨d,by simp [hd],by omega,Nat.mul_pos (by omega) hx,Nat.dvd_mul_right _ _,
      Nat.mul_div_cancel_left _ (by omega)⟩
  exact List.mem_map.mpr ⟨x,div,z⟩

theorem Copies.three_gates (h : Copies x 1 18) :
    Rank.block 2 3 0 (6*x+32) = true ∧
    Rank.block 2 3 0 (6*x+33) = true ∧ Rank.block 2 3 0 (6*x+34) = true := by
  obtain ⟨a,b,c⟩ := initial_zeros
  have two : Same (2*x) 0 18 := h 1 0 (by decide) (by decide)
  have three : Same (3*x) 0 18 := h 0 1 (by decide) (by decide)
  have l : Z (3*x+16) := (three 16 (by decide) (by decide)).mpr b
  have m : Z (2*x+11) := (two 11 (by decide) (by decide)).mpr a
  have r : Z (3*x+17) := (three 17 (by decide) (by decide)).mpr c
  rw [show 6*x+32 = 2*(3*x+16) by omega,show 6*x+33 = 3*(2*x+11) by omega,
    show 6*x+34 = 2*(3*x+17) by omega]
  exact ⟨shut 2 (by decide) (by omega) l,shut 3 (by decide) (by omega) m,
    shut 2 (by decide) (by omega) r⟩

/-- A purely local sufficient condition, independent of automaticity. -/
theorem uniform_of_returns (hits : ∀ A, ∃ x, A < x ∧ x ≤ A+C ∧ Copies x 1 18) :
    PaperBound 2 3 (12*C+749) := by
  rw [show 12*C+749 = 2*(6*C+32)+685 by omega]
  apply Rank.bound_of_zero23
  intro a p q hp hq n hn
  obtain ⟨y,lo,hi,good⟩ := hits (a/6)
  obtain ⟨l,m,r⟩ := good.three_gates
  have frame (f : Nat → Bool) (play : Rank.Tracks 2 3 a (Rank.block 2 3 0) f) :
      Rank.frame 2 f (6*y+32) = Rank.pack false false false false := by
    rw [Rank.frame,ite_eq_right (by decide : ¬2 = 1),
      play (6*y+32) (by omega),play (6*y+32+1) (by omega),play (6*y+32+2) (by omega),
      show 6*y+32+1 = 6*y+33 by omega,show 6*y+32+2 = 6*y+34 by omega,l,m,r]
    rfl
  exact Rank.same_of_frame (.inr ⟨rfl,rfl⟩) hp hq (by omega) (Nat.le_refl _)
    ((frame p hp).trans (frame q hq).symm) n (by omega)

/-- A conditional positive resolution for the second game. The base
may be any integer greater than one. Only zeros need to be recognized. -/
theorem Deep.uniform (deep : Deep true) (M : DigitMachine b N f)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) : ∃ c, PaperBound 2 3 c := by
  obtain ⟨C,h⟩ := deep.bounded_returns M reads hb 1
  have width : 18 ≤ b^18 := Nat.le_of_lt (Nat.lt_pow_self hb)
  refine ⟨_,uniform_of_returns (C := C*b^18) ?_⟩
  intro A
  obtain ⟨x,lo,hi,_,copy⟩ := h 18 A
  exact ⟨x,lo,hi,copy.trim width⟩

theorem Deep.value_uniform (deep : Deep true) (automatic : Automatic b (value 2 3))
    (hb : 1 < b) : ∃ c, PaperBound 2 3 c := by
  obtain ⟨_,⟨M⟩⟩ := automatic
  exact deep.uniform M (fun _ => Iff.rfl) hb

theorem Deep.nonautomatic (deep : Deep true) (no : ¬∃ c, PaperBound 2 3 c)
    (reads : ∀ n, Z n ↔ f n = 0) (hb : 1 < b) : ¬ Automatic b f := by
  rintro ⟨_,⟨M⟩⟩
  exact no (deep.uniform M reads hb)

end IMark.Long.Neighbours23
