import IMark.Research.SixWavesEvenSync
import IMark.Research.OddExamples

/-!
# The ratio-five family scaled by powers of three

Every member is pointwise convergent. Uniform convergence holds
exactly for the even exponents, including zero. Thus multiplying
both subtraction steps by three switches the answer at every step.
-/

namespace IMark.Long.SixWaves

theorem classification (k : Nat) :
    (∃ c, PaperBound (3^k) (5*3^k) c) ↔ 2 ∣ k := by
  cases k with
  | zero =>
    exact iff_of_true ⟨642,OddPulse.Examples.pair1_5.2⟩ (by decide)
  | succ k =>
    by_cases even : 2 ∣ k
    · have p : Power (3^(k+1)) k := ⟨rfl,even⟩
      exact iff_of_false (fun ⟨c,h⟩ => p.no_bound c h) (by omega)
    have p : Square (3^(k+1)) k := ⟨rfl,even⟩
    exact iff_of_true ⟨_,p.bound⟩ (by omega)

theorem all_pointwise (k : Nat) : Rank.Pointwise (3^k) (5*3^k) := by
  cases k with
  | zero =>
    exact (OddPulse.pointwise_iff (u := 1) (v := 5) (by constructor <;> decide)).mpr
      ⟨642,OddPulse.Examples.pair1_5.2⟩
  | succ k =>
    by_cases even : 2 ∣ k
    · exact Power.pointwise (j := k) ⟨rfl,even⟩
    have p : Square (3^(k+1)) k := ⟨rfl,even⟩
    exact fun a => ⟨a+281*3^(k+1),fun _ hf _ => p.full hf⟩

theorem alternate (k : Nat) :
    (∃ c, PaperBound (3^(k+1)) (5*3^(k+1)) c) ↔
      ¬ ∃ c, PaperBound (3^k) (5*3^k) c := by
  rw [classification,classification]
  omega

theorem positive (k : Nat) :
    PaperBound (3^(2*k+2)) (5*3^(2*k+2)) (281*3^(2*k+2)) :=
  Square.bound (j := 2*k+1) ⟨rfl,by omega⟩

end IMark.Long.SixWaves
