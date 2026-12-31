import IMark.Research.FirstGridTriangle
import IMark.Research.FirstGridLocal23

/-!
# The twenty-row obstruction for the second game
-/

namespace IMark.Long.FirstGrid23

variable {q A B c d m : Nat}

abbrev divisors := FirstGrid.divisors
abbrev phase := FirstGrid.phase

theorem phase_mul (q d i : Nat) (hi : ¬5 ∣ i) :
    (i*phase q (d*i))%5 = phase q d%5 :=
  FirstGrid.phase_mul q d i hi

open Tracks

/-- Either member of the pair excludes a zero at the intervening
position two or three steps past the first member. -/
theorem DenseAt.exclude (h : DenseAt q A B d) (hd : 0 < d)
    (hl : A+d*3 ≤ d*m) (hu : d*m ≤ B) (hm : m%5 = (phase q d+2)%5 ∨ m%5 = (phase q d+3)%5) : ¬ Z m := by
  have big := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.le_add_left (d*3) A) hl) hd
  have step (i : Nat) (hi : i = 2 ∨ i = 3) (h₅ : (m-i)%5 = phase q d%5) : ¬ Z m := by
    have eq : d*(m-i) + d*i = d*m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have := Nat.mul_le_mul_left d (show i ≤ 3 by omega)
    rcases h (m-i) h₅ (by omega) (by omega) with hz|hz
    · rcases hi with rfl|rfl
      · simpa only [Nat.sub_add_cancel (by omega : 2 ≤ m)] using add_u_ne (by decide) hz
      simpa only [Nat.sub_add_cancel big] using add_v_ne (by decide) hz
    · intro z
      rcases hi with rfl|rfl
      · exact add_v_ne (by decide) z (by rwa [show m+3 = m-2+5 by omega])
      exact add_u_ne (by decide) z (by rwa [show m+2 = m-3+5 by omega])
  rcases hm with a|a
  · exact step 2 (.inl rfl) (by omega)
  exact step 3 (.inr rfl) (by omega)

theorem Dense.exclude (h : Dense A B d) (hd : 0 < d)
    (hl : A+d*3 ≤ d*m) (hu : d*m ≤ B) (hm : m%5 = 2 ∨ m%5 = 3) : ¬ Z m :=
  DenseAt.exclude h hd hl hu (by simpa [phase,FirstGrid.phase] using hm)

theorem not_both_dense_at (hc : PaperBound 2 3 c) (hd : 0 < d)
    (hw : A+d*(c+40) ≤ B) (x : DenseAt q A B (d*2)) (y : DenseAt q A B (d*3)) : False :=
  FirstGrid.not_both_dense_at rules.star hc hd hw x y

theorem not_all_dry_at (hc : PaperBound 2 3 c) (hd : 0 < d)
    (hw : A+d*(c+40) ≤ B) (h : DryAt q A B d)
    (x : DryAt q A B (d*2)) (y : DryAt q A B (d*3)) : False :=
  FirstGrid.not_all_dry_at rules.star hc hd hw h x y

theorem not_both_dense (hc : PaperBound 2 3 c) (hd : 0 < d)
    (hw : A+d*(c+40) ≤ B) (x : Dense A B (d*2)) (y : Dense A B (d*3)) : False :=
  not_both_dense_at hc hd hw x y

theorem not_all_dry (hc : PaperBound 2 3 c) (hd : 0 < d)
    (hw : A+d*(c+40) ≤ B) (h : Dry A B d)
    (x : Dry A B (d*2)) (y : Dry A B (d*3)) : False :=
  not_all_dry_at hc hd hw h x y

theorem mixed_at (r : Nat) (hc : PaperBound 2 3 c) (hw : A+54*(c+1000) ≤ B) :
    ∃ d, d ∈ divisors ∧ ¬ DenseAt r A B d ∧ ¬ DryAt r A B d :=
  FirstGrid.mixed_at rules r hc hw

theorem mixed (hc : PaperBound 2 3 c) (hw : A+54*(c+1000) ≤ B) :
    ∃ d, d ∈ divisors ∧ ¬ Dense A B d ∧ ¬ Dry A B d := mixed_at 0 hc hw

end IMark.Long.FirstGrid23
