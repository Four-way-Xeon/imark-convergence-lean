import IMark.Research.FifthStairGame
import IMark.Research.WaitAutomatic
import IMark.Research.WaitGeometric

/-!
# Every rational direction between the computed slopes is geometric

Here d serves both as the exact divisor and as the base of the
synchronized representation. No proposed automaton is a premise.
-/

namespace IMark.Driven.Fifth.Stair

open Joint

variable {z : Nat} {F : Nat → Nat}

def Spectrum (d : Nat) (F : Nat → Nat) (l m r s : Nat) :=
  Synchronized d F ∧
  (∀ p q, LimitRatio F p q ↔ 0<q ∧ l*q≤p*m ∧ p*s≤r*q) ∧
  (∀ p q, LimitRatio F p q → ∃ h, Geometric d F true p q h) ∧
  ∀ p q, l*q<p*m → p*s<r*q →
    ∃ h : Int, 0≤h ∧ h<(p+q:Nat) ∧ Geometric d F true p q h

private theorem key {R : Rules} {l m r s B C : Nat} (hz : 1<z)
    (aut : IMark.Long.Complexity.Automatic z R.value) (ex : R.ExactWait F)
    (lo : Lower F l m B) (hi : Upper F r s C) : Spectrum z F l m r s := by
  have sync := wait_of_automatic hz aut ex
  refine ⟨sync,interval ex.one lo hi,fun _ _ lim => rational_ray hz sync ex.one lim,?_⟩
  obtain ⟨_,_,A,read⟩ := sync
  intro p q u v
  obtain ⟨h,a,b,c⟩ := inner_ray hz read ex.one lo hi (t:=p) (v:=q) u v
  exact ⟨h,a,b,geometric (by omega) c⟩

theorem spectrum14 (hz : 1<z) (hm : z%5=1) :
    Spectrum z (First.lookup z) 0 1 (First.num z) (First.den z) := by
  have hd : 6≤z := by omega
  have form := (stairs hz hm).1
  exact key hz (one_four z hz hm).1 (exact14 hz hm)
    (First.lower hd form) (First.upper_reduced hd form)

theorem spectrum23 (hz : 1<z) (hm : z%5=1) :
    Spectrum z (Second.lookup z) (Second.downNum z) (Second.downDen z)
      (Second.upNum z) (Second.upDen z) := by
  have hd : 6≤z := by omega
  have form := (stairs hz hm).2
  exact key hz (two_three z hz hm).1 (exact23 hz hm)
    (Second.lower hd hm form) (Second.upper hd hm form)

theorem sharp14 (hz : 1<z) (hm : z%5=1) (A : Nat) (U L : Int) :
    (∀ a, A≤a → First.err (First.lookup z) (First.p z) (First.q z) a≤U ∧
        -(First.lookup z a:Int)≤L) ↔
      (First.top z:Int)≤U ∧ -(First.bottom z:Int)≤L :=
  First.optimal_constants (by omega) (stairs hz hm).1 A U L

theorem sharp23 (hz : 1<z) (hm : z%5=1) :
    Second.Sharp (Second.downScore z (Second.lookup z)) (-(Second.downGap z:Int))
      (-(Second.tailGap z:Int)) (Second.cutoff z) (Second.BottomHit z) (Second.LateHit z) ∧
    Second.Sharp (Second.upScore z (Second.lookup z)) (Second.upConstant z)
      (Second.upConstant z) 0 (Second.TopHit z) (Second.TopHit z) :=
  (Second.rates (by omega) hm (stairs hz hm).2).2.2.2

end IMark.Driven.Fifth.Stair
