import IMark.Research.FifthStairRates23Polynomials

/-!
# Both sharp sides when d is at least eleven

Every noninitial level attains the upper bound at the first start
of its fourth plateau, and the lower bound at the last start of its
second plateau. No initial exception is needed in this range.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

def UpperAt (d : Nat) (F : Nat → Nat) (a : Nat) :=
  upDen d*F a ≤ upNum d*a+upConstant d ∧
    (upDen d*F a=upNum d*a+upConstant d ↔ TopHit d a)

def LowerAt (d : Nat) (F : Nat → Nat) (a : Nat) :=
  downNum d*a+downGap d ≤ downDen d*F a ∧
    (downNum d*a+downGap d=downDen d*F a ↔ BottomHit d a)

private theorem off {x y : Nat} {P : Prop} (lt : x < y) : x ≤ y ∧ (x=y → P) :=
  ⟨Nat.le_of_lt lt,fun e => False.elim (Nat.ne_of_lt lt e)⟩

private theorem forward (hd : 11 ≤ d) (form : Formula23 d F) (a : Nat) :
    (upDen d*F a ≤ upNum d*a+upConstant d ∧
      (upDen d*F a=upNum d*a+upConstant d → TopHit d a)) ∧
    (downNum d*a+downGap d ≤ downDen d*F a ∧
      (downNum d*a+downGap d=downDen d*F a → BottomHit d a)) := by
  have h6 : 6 ≤ d := by omega
  have ⟨p1,p2⟩ := positive h6
  rcases schedule h6 form a with ⟨le,eq⟩|⟨h,branch⟩
  · have small := initial_upper hd
    have first := Nat.mul_le_mul_left (upDen d) (by omega : F a ≤ B d 0+1)
    have down := (lower_polynomials hd 0).1
    refine ⟨off (by omega),off ?_⟩
    exact bottom_strict eq (by rwa [← Nat.add_assoc]) down
  obtain ⟨ab,bc,cd,da⟩ := upper_polynomials hd h
  obtain ⟨_,ab',bc',cd',da'⟩ := lower_polynomials hd h
  rcases branch with ⟨lo,hi,eq⟩|⟨lo,hi,eq⟩|⟨lo,hi,eq⟩|⟨lo,hi,eq⟩
  · exact ⟨off (top_strict eq (by omega) ab),
      off (bottom_strict eq (by rwa [← Nat.add_assoc]) ab')⟩
  · obtain ⟨le,same⟩ := bottom_edge eq (by rwa [← Nat.add_assoc]) p2 bc'
    refine ⟨off (top_strict eq (by omega) bc),le,?_⟩
    intro hit
    rw [BottomHit,ite_eq_right (by omega : d≠6)]
    exact ⟨h,by rw [Nat.add_assoc]; exact same.mp hit⟩
  · exact ⟨off (top_strict eq (by omega) cd),
      off (bottom_strict eq (by rwa [← Nat.add_assoc]) cd')⟩
  · obtain ⟨le,same⟩ := top_edge eq (by omega) p1 da
    refine ⟨⟨le,?_⟩,off (bottom_strict eq (by rwa [← Nat.add_assoc]) da')⟩
    intro hit
    rw [TopHit,ite_eq_right (by omega : d≠6)]
    exact ⟨h,by rw [Nat.add_assoc]; exact same.mp hit⟩

theorem large (hd : 11 ≤ d) (form : Formula23 d F) (a : Nat) :
    UpperAt d F a ∧ LowerAt d F a := by
  have h6 : 6 ≤ d := by omega
  have ⟨p1,p2⟩ := positive h6
  obtain ⟨⟨ub,uh⟩,⟨lb,lh⟩⟩ := forward hd form a
  refine ⟨⟨ub,uh,?_⟩,⟨lb,lh,?_⟩⟩
  · intro goal
    rw [TopHit,ite_eq_right (by omega : d≠6)] at goal
    obtain ⟨h,mark⟩ := goal
    have next := (gaps h6 h).2.2.2.2
    have eq : a+F a=B d (h+1)+1 :=
      (form.2 h).2.2.2 a (show D d h < a+11*d+3 by omega)
        (show a+8*d+3 ≤ A d (h+1) by omega)
    have exactEdge := (upper_polynomials hd h).2.2.2
    exact (top_edge eq (by omega) p1 exactEdge).2.mpr (by omega)
  · intro goal
    rw [BottomHit,ite_eq_right (by omega : d≠6)] at goal
    obtain ⟨h,mark⟩ := goal
    have prev := (gaps h6 h).2.2.1
    have eq : a+F a=D d h+1 :=
      (form.2 h).2.1 a (show B d h < a+11*d+3 by omega) (Nat.le_of_eq mark)
    have exactEdge := (lower_polynomials hd h).2.2.1
    exact (bottom_edge eq (by omega) p2 exactEdge).2.mpr (by omega)

end IMark.Driven.Fifth.Stair.Second
