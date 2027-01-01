import IMark.Research.FifthStairRates14Algebra

/-!
# Exact extremizers of the first staircase

There are no exceptional early starts. Every y marker gives two
consecutive extremizers, first a minimum of the delay and then a
maximum of its error at the upper slope.
-/

namespace IMark.Driven.Fifth.Stair.First

def Peak (d a : Nat) : Prop := ∃ h, a+6*d+5 = y d h

def Trough (d a : Nat) : Prop :=
  ∃ h, a+6*d+6 = x d h ∨ a+6*d+6 = y d h

variable {d : Nat} {F : Nat → Nat}

private theorem sharp_at (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    bottom d ≤ F a ∧ q d*F a ≤ p d*a+top d ∧
      (F a = bottom d → Trough d a) ∧
      (q d*F a = p d*a+top d → Peak d a) := by
  unfold bottom
  rcases cover hd a with early | ⟨l,r,edge,lo,hi⟩
  · unfold wide at early
    have e : a+F a = x d 0+1 := form.1 a (by change a+6*d+6 ≤ x d 0;omega)
    have strict := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_left (q d) (show F a ≤ x d 0+1 by omega)) (prefix_strict hd)
    exact ⟨by omega,by omega,fun _ => ⟨0,.inl (by omega)⟩,fun _ => False.elim (by omega)⟩
  unfold wide at lo hi
  obtain ⟨loss,pair,hit⟩ := edge.error hd
  have gap := edge.gap hd
  have span := edge.span form
  by_cases short : a+5*d+4 ≤ l
  · have e := span.1 a (by omega) short
    have error := error_identity hd (a := a) (c := F a) (z := 0) pair (by omega)
    rw [Nat.mul_zero] at error
    have le := Nat.mul_le_mul_left (mass d) (show l ≤ a+6*d+5 by omega)
    refine ⟨by omega,by omega,fun _ => False.elim (by omega),?_⟩
    intro eq
    obtain ⟨h,eh⟩ := hit (by omega)
    have at_start : a+6*d+5=l := Nat.eq_of_mul_eq_mul_left (mass_pos hd) (by omega)
    exact ⟨h,at_start.trans eh⟩
  have e := span.2 a (by omega) (by omega)
  have error := error_identity hd (a := a) (c := F a) (z := 3) pair (by omega)
  have le := Nat.mul_le_mul_left (mass d) (show l+(d+2) ≤ a+6*d+5 by omega)
  rw [Nat.mul_add] at le
  have strict := wide_cost hd
  rw [Nat.mul_comm 3] at strict
  refine ⟨by omega,by omega,?_,fun _ => False.elim (by omega)⟩
  intro eq
  have marker : a+6*d+6 = r := by omega
  cases edge with
  | first h => exact ⟨h,.inr marker⟩
  | second h => exact ⟨h+1,.inl marker⟩

theorem lower_bound (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    bottom d ≤ F a := (sharp_at hd form a).1

theorem upper_bound (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    q d*F a ≤ p d*a+top d := (sharp_at hd form a).2.1

theorem bottom_iff (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    F a = bottom d ↔ Trough d a := by
  refine ⟨(sharp_at hd form a).2.2.1,?_⟩
  have last {l r : Nat} (edge : Adjacent d l r) (eq : a+6*d+6 = r) :
      F a = bottom d := by
    have gap := edge.gap hd
    have e := (edge.span form).2 a (by omega) (by omega)
    unfold bottom
    omega
  rintro ⟨h,left|right⟩
  · cases h with
    | zero =>
      have e : a+F a = x d 0+1 := form.1 a (Nat.le_of_eq left)
      unfold bottom
      omega
    | succ h => exact last (.second h) left
  exact last (.first h) right

theorem top_iff (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    q d*F a = p d*a+top d ↔ Peak d a := by
  refine ⟨(sharp_at hd form a).2.2.2,?_⟩
  rintro ⟨h,at_start⟩
  have gap := (spacing hd h).2
  have span : Span14 d (y d h) (x d (h+1)) F := (form.2 h).2
  have e := span.1 a (by omega) (by omega)
  have pair : q d*x d (h+1)+0 = mass d*y d h+offset d := second_pair hd h
  have error := error_identity hd (a := a) (c := F a) (z := 0) pair (by omega)
  rw [at_start,Nat.mul_zero] at error
  omega

/-- Arbitrarily far out, a minimum of F is immediately followed by a
maximum of the linear error. -/
theorem adjacent_extrema (hd : 6 ≤ d) (form : Formula14 d F) (A : Nat) :
    ∃ a, A ≤ a ∧ F a = bottom d ∧ q d*F (a+1) = p d*(a+1)+top d := by
  have large := cofinal hd A
  unfold wide at large
  have := (spacing hd A).1
  refine ⟨y d A-(6*d+6),by omega,?_,?_⟩
  · exact (bottom_iff hd form _).mpr ⟨A,.inr (by omega)⟩
  exact (top_iff hd form _).mpr ⟨A,by omega⟩

def isPeak (d a : Nat) := decide (q d*lookup d a = p d*a+top d)
def isTrough (d a : Nat) := decide (lookup d a = bottom d)

theorem isPeak_iff (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    isPeak d a = true ↔ Peak d a := by
  rw [isPeak,lookup_eq hd form,decide_eq_true_eq,top_iff hd form]

theorem isTrough_iff (hd : 6 ≤ d) (form : Formula14 d F) (a : Nat) :
    isTrough d a = true ↔ Trough d a := by
  rw [isTrough,lookup_eq hd form,decide_eq_true_eq,bottom_iff hd form]

end IMark.Driven.Fifth.Stair.First
