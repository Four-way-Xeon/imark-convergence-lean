import IMark.Research.RayScaleCost
import IMark.Research.RaySlopeBudget
import IMark.Research.RayFloor

/-!
# A shorter onset for moving-interval estimates

At level p, one late centre gives 2p separated samples per shell.
Each provides five units of deficit. In the absence of such a centre
the ray law already applies, so the exact slope controls each shell.
-/

namespace IMark.Long.Cascade.ScaleCost

open Rank Density PhaseDensity OutcomeLoss Direction

variable {u v p M w j : Nat}

def exponentAt (u p : Nat) := rateAt u*(2*p)+55

private theorem several (g : Star u v) (hit : Late u v (2*p)) (hp : 1 ≤ p)
    (hm : 3^(exponentAt u p) ≤ M) (hw : 3^(10*j)*M ≤ M+w) :
    10*p*j ≤ total (deficit u v) M w := by
  induction j generalizing M w with
  | zero => simp
  | succ j ih =>
    have eq : 3^(10*(j+1))*M = 3^(10*j)*(59049*M) := by
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_assoc,show 3^10=59049 by decide]
    rw [eq] at hw
    have big := Nat.le_mul_of_pos_left (59049*M) (Nat.pow_pos (n := 10*j) (by decide : 0 < 3))
    have first := per_shell g hit (by omega) hm (show 59048*M ≤ 59048*M by omega)
    have tail := ih (M := 59049*M) (w := w-59048*M) (by omega) (by omega)
    rw [show w = 59048*M+(w-59048*M) by omega,total_add,
      show M+59048*M=59049*M by omega,Nat.mul_succ]
    omega

private theorem large (u : Nat) (hp : 1 ≤ p) :
    5 ≤ startAt u (2*p) ∧
    4*SlopeBudget.onset u (startAt u (2*p)) ≤ 3^(exponentAt u p) := by
  have pos : 5 ≤ startAt u (2*p) :=
    Nat.le_trans (by decide : 5 ≤ 3^2)
      (Nat.pow_le_pow_right (by decide : 0 < 3)
        (show 2 ≤ (rateAt u-6)*(2*p)+47 by omega))
  have factor : 4782969*startAt u (2*p) ≤ 3^(exponentAt u p) := by
    unfold startAt exponentAt
    rw [show 4782969=3^14 by decide,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold rateAt
    split <;> omega
  refine ⟨pos,Nat.le_trans ?_ factor⟩
  unfold SlopeBudget.onset
  split <;> omega

theorem intervals (g : Star u v) (h : Lower u v p) (hp : 1 ≤ p) :
    IntervalLower u v p (3^(exponentAt u p)) := by
  by_cases hit : Late u v (2*p)
  · intro M w j _ hm room
    let a := j/10+1
    have up : 3^(10*a)*M ≤ M+w :=
      Nat.le_trans (Nat.mul_le_mul_right M
        (Nat.pow_le_pow_right (by decide) (by unfold a; omega))) room
    have lower := several g hit hp hm up
    have pay := Nat.mul_le_mul_left p (show j+1 ≤ 10*a by unfold a; omega)
    rw [← Nat.mul_assoc,Nat.mul_comm p 10] at pay
    have := deficit_upper g M w
    omega
  obtain ⟨pos,bound⟩ := large u hp
  have none : ∀ x, startAt u (2*p) ≤ x → 5 ∣ x → value u v x ≠ 0 :=
    fun x hx hd hz => hit ⟨x,hx,hd,hz⟩
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have law := SlopeBudget.classify14 pos none
    have le := h.le (.inl ⟨rfl,rfl⟩) (rate14 law)
    have low : ShellLower 1 4 p (3^(exponentAt 1 p)) 5 1 := by
      intro n hn
      have := law.exact (n := n) (by omega)
      rw [show 2*(5*n) = 10*n by omega]
      omega
    exact low.intervals (.inl ⟨rfl,rfl⟩) (by decide) (by decide) (by decide)
  have law := SlopeBudget.classify23 pos none
  have le := h.le (.inr ⟨rfl,rfl⟩) (rate23 law)
  have low : ShellLower 2 3 p (3^(exponentAt 2 p)) 120 6 := by
    intro n hn
    have := RayCounts.exact_count law (n := n) (by omega)
    rw [show 2*(120*n) = 240*n by omega]
    omega
  exact low.intervals (.inr ⟨rfl,rfl⟩) (by decide) (by decide) (by decide)

theorem moving (g : Star u v) (h : Lower u v p) (hp : 14 ≤ p)
    (hm : 3^(exponentAt u p) ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    p*j+5*count u v M w ≤ 2*w :=
  (intervals g h (by omega)).local hp
    (Nat.le_trans (Nat.pow_pos (by decide)) hm) hm hw

theorem moving14 (hm : 3^1668055 ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    1000*j+5*count 1 4 M w ≤ 2*w :=
  moving (.inl ⟨rfl,rfl⟩) prefix1000 (by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show exponentAt 1 1000 ≤ 1668055 by decide)) hm) hw

theorem moving23 (hm : 3^5040055 ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    1500*j+5*count 2 3 M w ≤ 2*w :=
  moving (.inr ⟨rfl,rfl⟩) prefix1500 (by decide)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show exponentAt 2 1500 ≤ 5040055 by decide)) hm) hw

end IMark.Long.Cascade.ScaleCost
