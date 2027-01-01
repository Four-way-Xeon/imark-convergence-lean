import IMark.Research.CommonRayCharges
import IMark.Research.RaySlopeBlock
import IMark.Research.RayActual14
import IMark.Research.RayActual23

/-!
# One finite common-win count for a whole coefficient budget

For any p, one aligned interval tests all q up to p at once. Every
trigger in either game costs five units of excess per separated
sample. The four omitted window starts at the right are absorbed by
one additional sample.
-/

namespace IMark.Long.CommonRay

open Rank CommonThin Density PhaseDensity Cascade OutcomeLoss

variable {u v a b k p q n : Nat}

def threshold (p : Nat) := 3^(1731*(10*p+1)+2)
def baseline (n : Nat) := 59048*(24*n)
def read (n : Nat) := wins (120*n-6) (blockLength n)

private theorem pay (g : Star u v) (A N : Nat) :
    total (deficit u v) A N + N ≤ 5*wins A (N+4) := by
  apply Nat.le_trans _ (CommonThin.upper A N)
  induction N generalizing A with
  | zero => simp [total]
  | succ N ih =>
    have w : deficit u v A + 1 ≤ CommonThin.window A := by
      have l := joint_lower A 5
      have m := (window_info (.inl ⟨rfl,rfl⟩ : Row 1 4) A).1
      have s := (window_info (.inr ⟨rfl,rfl⟩ : Row 2 3) A).1
      unfold deficit CommonThin.window
      unfold Density.window at *
      rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    rw [total,total]
    have := ih (A+1)
    omega

private theorem charged (g : Star u v) (h : Trigger u v (10*p+1))
    (l : threshold p ≤ n) : baseline n+10*p < read n := by
  have pos : 1 ≤ n := Nat.le_trans (Nat.pow_pos (by decide)) l
  have big : 3^ChargeFive.cost u (10*p+1) ≤ 120*n-6 := by
    have bound : ChargeFive.cost u (10*p+1) ≤ 3+(1731*(10*p+1)+2) := by
      unfold ChargeFive.cost shellCost
      split <;> omega
    have e := Nat.pow_le_pow_right (by decide : 0 < 3) bound
    rw [Nat.pow_add 3 3] at e
    unfold threshold at l
    omega
  have tall := ChargeFive.deficit_of_hit g h (by omega) big (w := blockLength n-4)
    (by unfold blockLength;omega)
  have upper := pay g (120*n-6) (blockLength n-4)
  rw [Nat.sub_add_cancel (by unfold blockLength;omega : 4 ≤ blockLength n)] at upper
  unfold read baseline
  unfold blockLength at *
  omega

private theorem absent (g : Star u v) {r : Nat} (h : OutcomeLoss.Linear u v r)
    (l : r ≤ 5*p) : ¬ Trigger u v (10*p+1) := by
  rintro ⟨x,lo,d,z⟩
  have up : SlopeBudget.cutoff u (5*p) ≤ 3^(shellCost u*(10*p+1)) := by
    apply Nat.pow_le_pow_right (by decide)
    unfold SlopeBudget.coefficient shellCost
    split <;> omega
  exact SlopeBudget.no_centers g h l (Nat.le_trans up lo) d z

private theorem excludes (e : Exact q) (l : q ≤ p) :
    ¬ Trigger 1 4 (10*p+1) ∧ ¬ Trigger 2 3 (10*p+1) := by
  obtain ⟨a,b,h⟩ := rules_iff.mp (failure_iff_exact.mpr ⟨q,e⟩)
  rw [e.unique h.has_exact] at l
  unfold coefficient eventCount ends pairCount at l
  exact ⟨absent (.inl ⟨rfl,rfl⟩) (Direction.rate14 h.first) (by omega),
    absent (.inr ⟨rfl,rfl⟩) (Direction.rate23 h.second) (by unfold RayCounts.loss;omega)⟩

private theorem ready (l : threshold p ≤ n)
    (a : ¬ Trigger 1 4 (10*p+1)) (b : ¬ Trigger 2 3 (10*p+1)) :
    ∃ q, Exact q ∧ read n=baseline n+10*q := by
  let N := 3^(875*(10*p+1))
  let M := 3^(1721*(10*p+1))
  have h : Rules (7800*(N+200)) (1700*(M+200)) :=
    ⟨SparseWaves.RayCode14.actual_law N (fun x l d z => a ⟨x,l,d,z⟩),
      SparseWaves.RayCode23.actual_law M (fun x l d z => b ⟨x,l,d,z⟩)⟩
  have size : N ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have large : 3^4 ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have bound : 3^12*M ≤ n := by
    apply Nat.le_trans _ l
    unfold threshold M
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e := h.nested (n := n) (by unfold cut;omega) 10
  refine ⟨_,h.has_exact,?_⟩
  rw [show 3^10=59049 by decide,
    show 120*(n*59049-n)=blockLength n by unfold blockLength;omega,
    show 24*(n*59049-n)=baseline n by unfold baseline;omega] at e
  exact e

private theorem alternative (l : threshold p ≤ n) :
    (baseline n+10*p < read n ∧ ∀ q, q ≤ p → ¬ Exact q) ∨
    ∃ q, Exact q ∧ read n=baseline n+10*q := by
  by_cases a : Trigger 1 4 (10*p+1)
  · exact .inl ⟨charged (.inl ⟨rfl,rfl⟩) a l,fun _ e h => (excludes h e).1 a⟩
  by_cases b : Trigger 2 3 (10*p+1)
  · exact .inl ⟨charged (.inr ⟨rfl,rfl⟩) b l,fun _ e h => (excludes h e).2 b⟩
  exact .inr (ready l a b)

theorem read_floor (l : threshold p ≤ n) (low : ∀ q, Exact q → p ≤ q) :
    baseline n+10*p ≤ read n := by
  rcases alternative l with ⟨hi,_⟩ | ⟨r,e,h⟩
  · omega
  have := low r e
  omega

theorem read_iff (l : threshold p ≤ n) (le : q ≤ p) :
    read n=baseline n+10*q ↔ Exact q := by
  rcases alternative l with ⟨hi,none⟩|⟨r,h,e⟩
  · exact iff_of_false (by omega) (none _ le)
  constructor
  · intro a
    exact (show r=q by omega) ▸ h
  · intro s
    rwa [s.unique h]

theorem above_iff (l : threshold p ≤ n) :
    baseline n+10*p < read n ↔ ∀ q, q ≤ p → ¬ Exact q := by
  constructor
  · intro big q le e
    have := (read_iff l le).mpr e
    omega
  · intro no
    rcases alternative l with ⟨a,_⟩|⟨q,w,e⟩
    · exact a
    · have : p < q := Nat.lt_of_not_ge fun le => no q le w
      omega

end IMark.Long.CommonRay
