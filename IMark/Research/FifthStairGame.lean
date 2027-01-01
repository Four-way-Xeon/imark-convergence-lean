import IMark.Research.FifthStairFormula
import IMark.Research.FifthStairRates14
import IMark.Research.FifthStairRates23
import IMark.Research.WaitInterval

/-!
# Executable optimal waits, with no hypothesis on the wait function

These statements quantify over every legal seed and every natural
starting heap. Both rules have just one exact divisor.
-/

namespace IMark.Driven.Fifth.Stair

variable {z : Nat} {F : Nat → Nat}

theorem exact14 (hz : 1<z) (hm : z%5=1) :
    (row14 z hz).ExactWait (First.lookup z) := by
  obtain ⟨F,ex⟩ := (row14 z hz).pointwise_iff_exact.mp (one_four z hz hm).2.1
  have e := funext (First.lookup_eq (by omega : 6≤z) (first_pair hz hm ex))
  rwa [e]

theorem exact23 (hz : 1<z) (hm : z%5=1) :
    (row23 z hz).ExactWait (Second.lookup z) := by
  obtain ⟨F,ex⟩ := (row23 z hz).pointwise_iff_exact.mp (two_three z hz hm).2.1
  have e := funext (Second.lookup_correct (by omega : 6≤z) (second_pair hz hm ex))
  rwa [e]

private theorem waits {R : Rules} (ex : R.ExactWait F) (a c : Nat) :
    R.Waits a c ↔ F a≤c :=
  ⟨(ex a).2 c,fun h => (ex a).1.later h⟩

theorem waits14 (hz : 1<z) (hm : z%5=1) (a c : Nat) :
    (row14 z hz).Waits a c ↔ First.lookup z a≤c := waits (exact14 hz hm) a c

theorem waits23 (hz : 1<z) (hm : z%5=1) (a c : Nat) :
    (row23 z hz).Waits a c ↔ Second.lookup z a≤c := waits (exact23 hz hm) a c

/-- The games satisfy their formulae, including every boundary. -/
theorem stairs (hz : 1<z) (hm : z%5=1) :
    Formula14 z (First.lookup z) ∧ Formula23 z (Second.lookup z) :=
  ⟨first_pair hz hm (exact14 hz hm),second_pair hz hm (exact23 hz hm)⟩

theorem limits14 (hz : 1<z) (hm : z%5=1) (p q : Nat) :
    Joint.LimitRatio (First.lookup z) p q ↔
      0<q ∧ p*First.den z≤First.num z*q := by
  have hd : 6≤z := by omega
  have form := (stairs hz hm).1
  simpa only [Nat.zero_mul,Nat.zero_le,true_and] using
    Joint.interval (exact14 hz hm).one (First.lower hd form)
      (First.upper_reduced hd form) p q

theorem limits23 (hz : 1<z) (hm : z%5=1) (p q : Nat) :
    Joint.LimitRatio (Second.lookup z) p q ↔
      0<q ∧ Second.downNum z*q≤p*Second.downDen z ∧
        p*Second.upDen z≤Second.upNum z*q := by
  have hd : 6≤z := by omega
  have form := (stairs hz hm).2
  exact Joint.interval (exact23 hz hm).one (Second.lower hd hm form)
    (Second.upper hd hm form) p q

/-- Concrete ratios for d=6. The much longer wait in the second game
is forced even along its fastest subsequences of growing starts. -/
theorem six_limits (p q : Nat) :
    (Joint.LimitRatio (First.lookup 6) p q ↔ 0<q ∧ p*13≤20*q) ∧
    (Joint.LimitRatio (Second.lookup 6) p q ↔ 0<q ∧ 5*q≤p*19 ∧ p*2≤5*q) :=
  ⟨limits14 (by decide : 1<6) rfl p q,limits23 (by decide : 1<6) rfl p q⟩

end IMark.Driven.Fifth.Stair
