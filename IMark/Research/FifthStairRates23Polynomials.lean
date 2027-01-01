import IMark.Research.FifthStairRates23Marks

/-!
# Exact polynomial comparisons between plateau boundaries for d >= 11

Write d=11+k. After cancelling the common marker by the alignment
identity, the strict cases have positive slack with nonnegative
coefficients in k. These comparisons use only natural numbers.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

private theorem strict {x y E : Nat} (eq : x+E=y) (pos : 0 < E) : x < y := by omega

private theorem num (hd : 11 ≤ d) :
    upNum d=(d-1)*(3*d-4) ∧ upDen d=7*d-4 ∧ downNum d=2*(d-1) ∧ downDen d=5*d-2 := by
  simp [upNum,upDen,downNum,downDen,show d≠6 by omega]

private theorem up_eq (hd : 11 ≤ d) :
    upConstant d+(5*d+4)=33*d^3+15*d^2 := by
  have le : d ≤ d^2 := by
    rw [Nat.pow_succ,Nat.pow_one]
    exact Nat.le_mul_of_pos_right _ (by omega)
  rw [upConstant,ite_eq_right (by omega : d≠6),Nat.sub_sub,Nat.sub_add_cancel (by omega)]

private theorem gap_eq (hd : 11 ≤ d) : downGap d+14=56*d^2 := by
  have pos := Nat.pow_pos (n:=2) (by omega : 0 < d)
  rw [downGap,ite_eq_right (by omega : d≠6),Nat.sub_add_cancel (by omega)]

theorem initial_upper (hd : 11 ≤ d) : upDen d*(B d 0+1) < upConstant d := by
  have eq := up_eq hd
  have q : upDen d+4=7*d := by rw [(num hd).2.1];omega
  rw [show B d 0=d*(d*3+3) from rfl]
  refine strict (E:=12*d^3+6*d^2) ?_ ?_
  · grind
  have := Nat.pow_pos (n:=2) (by omega : 0 < d)
  omega

theorem upper_polynomials (hd : 11 ≤ d) (h : Nat) :
    let q := upDen d
    let s := upNum d+q
    let U := upConstant d
    q*(C d h+1)+s*(8*d+2) < s*A d h+U ∧
    q*(D d h+1)+s*(11*d+2) < s*B d h+U ∧
    q*(A d (h+1)+1)+s*(8*d+2) < s*C d h+U ∧
    q*(B d (h+1)+1)+s*(11*d+2) = s*D d h+U := by
  intro q s U
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨hp,hq,_⟩ := num hd
  have ep : upNum d=(k+10)*(3*k+29) := by
    rw [hp,show d-1=k+10 by omega,show 3*d-4=3*k+29 by omega]
  have eq : q=7*k+73 := by unfold q;omega
  have eu := up_eq hd
  have id := align d h
  have hz : 0 < R d h := by have := large_R (by omega : 6 ≤ d) h;omega
  rw [B_next,A_next,B_eq,C_eq,D_eq]
  refine ⟨?_,?_,?_,?_⟩
  · refine strict (E:=(3*k^2+40*k+85)*R d h+3*d*s) ?_ ?_
    · unfold U s q; grind
    have := Nat.mul_pos (by omega : 0 < 3*k^2+40*k+85) hz
    omega
  · refine strict (E:=(9*k^2+158*k+665)*R d h) ?_
      (Nat.mul_pos (by omega) hz)
    unfold U s q; grind
  · refine strict (E:=8*d*(k+10)*R d h+3*d*s) ?_ ?_
    · unfold U s q; grind
    have := Nat.mul_pos (Nat.mul_pos (by omega : 0 < 8*d) (by omega : 0 < k+10)) hz
    omega
  · unfold U s q; grind

theorem lower_polynomials (hd : 11 ≤ d) (h : Nat) :
    let q := downDen d
    let s := downNum d+q
    let L := downGap d
    s*A d h+L < q*(B d h+1)+s*(8*d+3) ∧
    s*B d h+L < q*(C d h+1)+s*(11*d+3) ∧
    s*C d h+L = q*(D d h+1)+s*(8*d+3) ∧
    s*D d h+L < q*(A d (h+1)+1)+s*(11*d+3) ∧
    s*A d (h+1)+L < q*(B d (h+1)+1)+s*(8*d+3) := by
  intro q s L
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨_,_,hp,hq⟩ := num hd
  have ep : downNum d=2*(k+10) := by omega
  have eq : q=5*k+53 := by unfold q;omega
  have el := gap_eq hd
  have id := align d h
  have hz : 0 < R d h := by have := large_R (by omega : 6 ≤ d) h;omega
  rw [B_next,A_next,B_eq,C_eq,D_eq]
  refine ⟨?_,?_,?_,?_,?_⟩
  · refine strict (E:=8*(k+10)*R d h) ?_ (Nat.mul_pos (by omega) hz)
    unfold L s q; grind
  · refine strict (E:=4*(k+10)*R d h+3*d*s) ?_ ?_
    · unfold L s q; grind
    have := Nat.mul_pos (by omega : 0 < 4*(k+10)) hz
    omega
  · unfold L s q; grind
  · refine strict (E:=(5*k^2+74*k+225)*R d h+3*d*s) ?_ ?_
    · unfold L s q; grind
    have := Nat.mul_pos (by omega : 0 < 5*k^2+74*k+225) hz
    omega
  · refine strict (E:=8*d*(k+10)*R d h) ?_
      (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hz)
    unfold L s q; grind

end IMark.Driven.Fifth.Stair.Second
