import IMark.Research.RayOneExact
import IMark.Research.RayOneMissing

/-!
# Complete single-divisor classification for subtractions one and two

Every d≥2 fails uniform convergence. Pointwise convergence holds
precisely when d is congruent to 1 modulo 3. In the other cases a
binary initialization can differ from the true word forever.
-/

namespace IMark.Driven.OneModThree

open IntervalSteps

def rules (n : Nat) (hn : 1 < n) : Rules :=
  ⟨[2,1],[n],2,by decide,by decide,by decide,by simp [hn]⟩

private theorem interval (n : Nat) (hn : 1 < n) : Interval (rules n hn) 3 := by
  refine ⟨by decide,?_⟩
  intro s
  simp [rules]
  omega

theorem all_divisors (n : Nat) (hn : 1 < n) :
    ((rules n hn).Pointwise ↔ n%3=1) ∧ ¬∃ c, (rules n hn).PaperBound c := by
  by_cases one : n%3=1
  · let k := n/3-1
    have eq : n=d k := by unfold d k;omega
    have e : rules n hn=game k := by
      unfold rules game
      congr
    rw [e]
    exact ⟨iff_of_true (pointwise k) one,(separation k).2.2⟩
  have fail := IntervalSteps.one (interval n hn) (by decide) rfl one
  refine ⟨iff_of_false fail one,?_⟩
  rintro ⟨c,h⟩
  exact fail (fun a _ _ f g => ⟨a+c,fun _ => (rules n hn).tail h f g⟩)

theorem persistent_iff (n : Nat) (hn : 1 < n) :
    (∃ A, ∀ a, A ≤ a → (rules n hn).Persistent a) ↔ n%3 ≠ 1 :=
  (rules n hn).failure_iff_persistent.symm.trans (not_congr (all_divisors n hn).1)

end IMark.Driven.OneModThree
