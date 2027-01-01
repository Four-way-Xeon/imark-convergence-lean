import IMark.Research.PulseEvenOpening
import IMark.Research.PulseEvenProof

/-!
# A mark in every interval from N to 3*N, starting at N = 9

In the game with subtractions 2 and 3 a mark is a losing multiple
of five or a losing heap one below a multiple of twenty.
The threshold is optimal, as the interval from 8 to 24 is empty.
-/

namespace IMark.Long.Pulse.Even

open Check

private structure Case where
  d : Nat
  r : Nat
  proof : Reject d r

private def casesList : List Case := [
  ⟨20,19,at20x19⟩,
  ⟨60,0,at60x0⟩,
  ⟨60,20,at60x20⟩,
  ⟨60,30,at60x30⟩,
  ⟨60,40,at60x40⟩,
  ⟨60,50,at60x50⟩,
  ⟨120,10,at120x10⟩,
  ⟨120,55,at120x55⟩,
  ⟨120,70,at120x70⟩,
  ⟨120,95,at120x95⟩,
  ⟨120,115,at120x115⟩,
  ⟨360,5,at360x5⟩,
  ⟨360,15,at360x15⟩,
  ⟨360,25,at360x25⟩,
  ⟨360,35,at360x35⟩,
  ⟨360,65,at360x65⟩,
  ⟨360,75,at360x75⟩,
  ⟨360,105,at360x105⟩,
  ⟨360,125,at360x125⟩,
  ⟨360,135,at360x135⟩,
  ⟨360,145,at360x145⟩,
  ⟨360,155,at360x155⟩,
  ⟨360,165,at360x165⟩,
  ⟨360,185,at360x185⟩,
  ⟨360,195,at360x195⟩,
  ⟨360,205,at360x205⟩,
  ⟨360,225,at360x225⟩,
  ⟨360,245,at360x245⟩,
  ⟨360,255,at360x255⟩,
  ⟨360,275,at360x275⟩,
  ⟨360,285,at360x285⟩,
  ⟨360,305,at360x305⟩,
  ⟨360,315,at360x315⟩,
  ⟨360,325,at360x325⟩,
  ⟨360,345,at360x345⟩,
  ⟨720,45,at720x45⟩,
  ⟨720,85,at720x85⟩,
  ⟨720,265,at720x265⟩,
  ⟨720,405,at720x405⟩,
  ⟨720,445,at720x445⟩,
  ⟨720,625,at720x625⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem complete :
    ∀ y ∈ List.range 720, (5 ∣ y ∨ 20 ∣ y+1) →
      ∃ c ∈ casesList, c.d ∣ 720 ∧ c.d ≤ 720 ∧ y%c.d = c.r := by decide +kernel

/-- The local transfer has no assumptions on the future of the game. -/
theorem later {x : Nat} (lo : 23040 ≤ x) (m : Mark x) : Later x := by
  have allowed := m.2
  obtain ⟨c,_,d,le,h⟩ := complete (x%720) (List.mem_range.mpr (by omega)) (by omega)
  rw [Nat.mod_mod_of_dvd _ d] at h
  exact c.proof.apply (by omega) h m

theorem interval {N : Nat} (lo : 9 ≤ N) :
    ∃ x, N ≤ x ∧ x ≤ 3*N ∧ Mark x := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases small : n+1 ≤ 23040
    · exact Opening.early (by omega) small
    obtain ⟨x,l,t,m⟩ := ih (by omega)
    by_cases eq : x = n
    · obtain ⟨y,up,hi,w⟩ := later (by omega) m
      exact ⟨y,by omega,by omega,w⟩
    exact ⟨x,by omega,by omega,m⟩

theorem threshold (B : Nat) :
    (∀ N, B ≤ N → ∃ x, N ≤ x ∧ x ≤ 3*N ∧ Mark x) ↔ 9 ≤ B := by
  constructor
  · intro all
    exact Nat.le_of_not_gt fun small => Opening.gap (all 8 (by omega))
  exact fun b _ lo => interval (Nat.le_trans b lo)

end IMark.Long.Pulse.Even
