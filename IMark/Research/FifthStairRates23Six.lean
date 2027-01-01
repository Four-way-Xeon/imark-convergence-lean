import IMark.Research.FifthStairRates23Large

/-!
# The base-six exception

The lower extremum has three exceptional starts and one early equality
at the eventual value. We isolate these in the initial copy of the
second plateau. On all later levels the width is at least 216.
-/

namespace IMark.Driven.Fifth.Stair.Second

variable {d h a : Nat} {F : Nat → Nat}

private theorem width_six (h : Nat) :
    (R 6 h=36 ∧ A 6 h=54) ∨ 216 ≤ R 6 h := by
  cases h with
  | zero => exact .inl ⟨rfl,rfl⟩
  | succ h =>
    have := large_R (by decide : 6 ≤ 6) h
    rw [R_succ]
    exact .inr (by omega)

private theorem forward_six (form : Formula23 6 F) (a : Nat) :
    (2*F a ≤ 5*a+370 ∧ (2*F a=5*a+370 → ∃ h, a+50=A 6 h)) ∧
    (5*a+1621 ≤ 19*F a ∧ (5*a+1621=19*F a ↔ a=147)) ∧
    (5*a+1693 ≤ 19*F a ↔ a≤144 ∨ 148≤a) ∧
    (5*a+1693=19*F a → a=144 ∨ ∃ h, a+69=D 6 h) := by
  rcases schedule (by decide : 6 ≤ 6) form a with ⟨hi,eq⟩|⟨h,br⟩
  · change a+8*6+3 ≤ 54 at hi
    change a+F a=126+1 at eq
    exact ⟨⟨by omega,fun _ => False.elim (by omega)⟩,
      ⟨by omega,by omega⟩,by omega,fun _ => .inl (by omega)⟩
  have big := width_six h
  have line := align 6 h
  rw [B_next,A_next,B_eq,C_eq,D_eq] at br
  rcases br with ⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩|⟨x,y,z⟩
  · exact ⟨⟨by omega,fun _ => ⟨h,by omega⟩⟩,
      ⟨by omega,by omega⟩,by omega,fun _ => .inl (by omega)⟩
  · exact ⟨⟨by omega,fun _ => False.elim (by omega)⟩,
      ⟨by omega,by omega⟩,by omega,fun _ => .inl (by omega)⟩
  · exact ⟨⟨by omega,fun _ => False.elim (by omega)⟩,
      ⟨by omega,by omega⟩,by omega,fun _ => .inr ⟨h,by rw [D_eq];omega⟩⟩
  · exact ⟨⟨by omega,fun _ => False.elim (by omega)⟩,
      ⟨by omega,by omega⟩,by omega,fun _ => .inl (by omega)⟩

theorem early (form : Formula23 6 F) (lo : 58 ≤ a) (hi : a ≤ 147) :
    a+F a=271 := by
  exact (form.2 0).2.1 a (by change 126 < a+11*6+3;omega)
    (by change a+8*6+3 ≤ 198;omega)

theorem six (form : Formula23 6 F) (a : Nat) :
    UpperAt 6 F a ∧ LowerAt 6 F a ∧
    (5*a+1693 ≤ 19*F a ↔ a≤144 ∨ 148≤a) ∧
    (5*a+1693=19*F a ↔ LateHit 6 a) := by
  obtain ⟨⟨le,t⟩,lo,ok,hits⟩ := forward_six form a
  refine ⟨⟨le,t,?_⟩,lo,ok,hits,?_⟩
  · change (∃ h, a+50=A 6 h) → 2*F a=5*a+370
    rintro ⟨h,e⟩
    have width := (gaps (by decide : 6 ≤ 6) h).2.1
    have eq : a+F a=C 6 h+1 := (form.2 h).1 a
      (show A 6 h < a+8*6+3 by omega) (show a+11*6+3 ≤ B 6 h by omega)
    rw [C_eq] at eq
    have := align 6 h
    omega
  · change (a=144 ∨ ∃ h, a+69=D 6 h) → 5*a+1693=19*F a
    rintro (rfl|⟨h,e⟩)
    · have := early form (a:=144) (by decide) (by decide)
      omega
    have width := (gaps (by decide : 6 ≤ 6) h).2.2.2.1
    have eq : a+F a=A 6 (h+1)+1 := (form.2 h).2.2.1 a
      (show C 6 h < a+8*6+3 by omega) (show a+11*6+3 ≤ D 6 h by omega)
    rw [A_next] at eq
    rw [D_eq] at e
    have := align 6 h
    omega

end IMark.Driven.Fifth.Stair.Second
