import IMark.Research.SparseGenerate
import IMark.Research.PulseFortyClause

/-!
# A short initial chain for the progression 40*n-1

Checked division windows cover the seven sample numbers
2, 12, 47, 282, 1692, 10074 and 60444. These give a witness in
[N,6*N) for all positive N through 20737.
-/

namespace IMark.Long.Pulse.Forty

open Sparse

def Sample (n : Nat) := value 2 3 (40*n-1) = 0

namespace Opening

private def small : List Line :=
  (sparse% 2 3 from 203034 length 12 seeds 0,0).1

private def middle : List Line :=
  (sparse% 2 3 from 805918 length 12 seeds 0,0).1

private def large : List Line :=
  (sparse% 2 3 from 4835518 length 12 seeds 0,0).1

private def Reads (p : Window) (i : Nat) :=
  p.start ≤ 40*i-1 ∧ 40*i-1-p.start < p.size ∧ p.bits.testBit (40*i-1-p.start) = true

private instance (p : Window) (i : Nat) : Decidable (Reads p i) := by
  unfold Reads
  infer_instance

private theorem read (ls : List Line) (j : Nat) {i : Nat} (ok : checked 2 3 ls = true)
    (b : Reads (get ls j) i) : Sample i := by
  have z := (checked_sound (by decide) (by decide) ok j _ b.2.1).mp b.2.2
  rw [Nat.add_sub_cancel' b.1] at z
  exact z

private theorem verified : checked 2 3 small = true := by decide +kernel

private theorem early (i : Nat) (h : i ∈ [2,12,47,282]) : Sample i := by
  have good : ∀ n ∈ [2,12,47,282], Reads (get small (small.length-1)) n := by decide +kernel
  exact read _ _ verified (good i h)

theorem cover {n : Nat} (lo : 1 ≤ n) (hi : n ≤ 20737) :
    ∃ m, n ≤ m ∧ m < 6*n ∧ Sample m := by
  by_cases h1 : n ≤ 2
  · exact ⟨2,h1,by omega,early _ (by decide)⟩
  by_cases h2 : n ≤ 12
  · exact ⟨12,h2,by omega,early _ (by decide)⟩
  by_cases h3 : n ≤ 47
  · exact ⟨47,h3,by omega,early _ (by decide)⟩
  by_cases h4 : n ≤ 282
  · exact ⟨282,h4,by omega,early _ (by decide)⟩
  by_cases h5 : n ≤ 1692
  · exact ⟨1692,h5,by omega,read small 1 verified (by decide +kernel)⟩
  by_cases h6 : n ≤ 10074
  · exact ⟨10074,h6,by omega,read middle 0 (by decide +kernel) (by decide +kernel)⟩
  exact ⟨60444,by omega,by omega,read large 0 (by decide +kernel) (by decide +kernel)⟩

end Opening
end IMark.Long.Pulse.Forty
