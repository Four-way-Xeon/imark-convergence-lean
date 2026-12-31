import IMark.Research.TurnsTen
import IMark.Research.TransferReverse
import IMark.Research.ResetWord

/-!
# The ten-step criterion without a prescribed third-row seed

An arbitrary initial history ending in 01 (zero bits, oldest first)
propagates this same pair every ten positions. Under a uniform bound
the third row must adopt the pair. The remaining interval then admits
two disjoint tracks on the original scale.
-/

namespace IMark.Long.Bands.Ten

open Tracks

variable {n m a c k A B r : Nat} {q : Nat → Bool}

abbrev gate := Rank.block 1 4 0

private theorem shut (he : 2 ∣ m) (hm : 0 < m) (hp : P (m/2)) : gate m = true := by
  rw [gate,Rank.block,decide_eq_true_eq]
  right
  exact List.mem_map.mpr ⟨m/2,mem_divisions.mpr
    ⟨2,by simp,by decide,hm,he,rfl⟩,hp⟩

private theorem even_free (he : 2 ∣ m) (hm : 0 < m)
    (hn : ¬P (m/2)) (hs : 6 ∣ m → P (m/6)) : gate m = false := by
  simp [gate,Rank.block,no_gate he hm hn hs]

private theorem odd_choice (he : 2 ∣ n) : gate (n+3) = false ∨ gate (n+5) = false := by
  apply Classical.byContradiction
  intro h
  have h₃ : 0 ∈ divValues 1 4 (n+3) := by
    by_cases e : 0 ∈ divValues 1 4 (n+3)
    · exact e
    exact False.elim (h (.inl (by simp [gate,Rank.block,e])))
  have h₅ : 0 ∈ divValues 1 4 (n+5) := by
    by_cases e : 0 ∈ divValues 1 4 (n+5)
    · exact e
    exact False.elim (h (.inr (by simp [gate,Rank.block,e])))
  have := gate_dvd h₃
  have := gate_dvd h₅
  omega

theorem pair_step (hq : Rank.Tracks 1 4 a gate q) (ha : a+3 ≤ n)
    (he : 2 ∣ n) (h : Inputs n) (hz : q (n-1) = false ∧ q n = true) :
    q (n+10-1) = false ∧ q (n+10) = true := by
  have z₁ : q (n+1) = false := by
    rw [hq _ (by omega),Nat.add_sub_cancel,hz.2]
    simp
  have z₂ : q (n+2) = false := by
    rw [hq _ (by omega),shut (by omega) (by omega) h.left]
    simp
  have z₄ : q (n+4) = false := by
    rw [hq _ (by omega),Nat.add_sub_cancel,hz.2]
    simp
  have z₆ : q (n+6) = false := by
    rw [hq _ (by omega),shut (by omega) (by omega) h.right]
    simp
  have z₉ : q (n+9) = false := by
    rcases odd_choice he with h₃|h₅
    · have y₃ : q (n+3) = true := by
        rw [hq _ (by omega),h₃,show n+3-1=n+2 by omega,
          show n+3-4=n-1 by omega,z₂,hz.1]
        rfl
      have z₇ : q (n+7) = false := by
        rw [hq _ (by omega),show n+7-4=n+3 by omega,y₃]
        simp
      have y₈ : q (n+8) = true := by
        have f : gate (n+8) = false := even_free (by omega) (by omega)
          (by rw [show (n+8)/2=(n+6)/2+1 by omega]; exact add_u_ne (by decide) h.right)
          h.eight
        rw [hq _ (by omega),f,show n+8-1=n+7 by omega,show n+8-4=n+4 by omega,z₇,z₄]
        rfl
      rw [hq _ (by omega),show n+9-1=n+8 by omega,y₈]
      simp
    have y₅ : q (n+5) = true := by
      rw [hq _ (by omega),h₅,show n+5-1=n+4 by omega,show n+5-4=n+1 by omega,z₄,z₁]
      rfl
    rw [hq _ (by omega),show n+9-4=n+5 by omega,y₅]
    simp
  have f : gate (n+10) = false := even_free (by omega) (by omega)
    (by rw [show (n+10)/2=(n+2)/2+4 by omega]; exact add_v_ne (by decide) h.left) h.ten
  rw [hq (n+10) (by omega),f,show n+10-1=n+9 by omega,show n+10-4=n+6 by omega,z₉,z₆]
  exact ⟨rfl,rfl⟩

theorem forced (hn : 4 ≤ n) (he : 2 ∣ n) (h : ∀ i, i < k → Inputs (n+10*i))
    (hc : PaperBound 1 4 c) (hk : c ≤ 10*k+3) : P (n+10*k) := by
  have g : Rank.Star 1 4 := .inl ⟨rfl,rfl⟩
  let p := Rank.fromBits 1 4 (n-3) gate 1
  have hp : Rank.Tracks 1 4 (n-3) gate p := Rank.fromBits_tracks g _ _ _
  have carried (j) (hj : j ≤ k) : p (n+10*j-1) = false ∧ p (n+10*j) = true := by
    induction j with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,p]
      rw [Rank.fromBits,ite_eq_right (by omega),Rank.fromBits,ite_eq_right (by omega),
        show n-3+4-1-(n-1)=1 by omega,show n-3+4-1-n=0 by omega]
      exact ⟨rfl,rfl⟩
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc]
      exact pair_step hp (by omega) (by omega) (h j hj) (ih (by omega))
  have e := (carried k (Nat.le_refl _)).2
  have truth := Rank.zero_tracks (real_follows (u := 1) (v := 4)
    (by decide) (by decide) (n-3))
  rw [Rank.zero_of_bound g hc (n-3) p _ hp truth _ (by omega)] at e
  exact of_decide_eq_true e

theorem aligned_bound (hn : 4 ≤ n) (he : 2 ∣ n) (hr : (3*n)%5 = (r+3)%5)
    (h₂ : Full 1 4 2 A B (r+3)) (h₆ : Flanks 6 A B r) (h₁₈ : Flanks 18 A B r)
    (hl : A ≤ 3*n) (hb : 3*n+30*k ≤ B) (hc : PaperBound 1 4 c) : 30*k ≤ 4*c+14 := by
  let j := (c+6)/10
  by_cases hj : j ≤ k
  · have h := projected_inputs he hr h₆ h₁₈ hl hb
    have hp := forced hn he (k := j) (fun i hi => h i (by omega)) hc (by unfold j; omega)
    have := bound (n := n+10*j) (k := k-j) (by omega) (by omega) (by omega)
      hp h₂ h₆ h₁₈ (by omega) (by omega) hc
    unfold j at *
    omega
  unfold j at *
  omega

/-- Only five projected residue classes are required, one at the
half scale and two each at the sixth and eighteenth scales. -/
theorem window_bound (h₂ : Full 1 4 2 A B (r+3)) (h₆ : Flanks 6 A B r)
    (h₁₈ : Flanks 18 A B r) (hc : PaperBound 1 4 c) : B ≤ A+4*c+84 := by
  let q := (A+17)/6
  let n := 2*(q+(r+8-q%5)%5)
  have lo : A+12 ≤ 3*n := by unfold n q; omega
  have hi : 3*n ≤ A+41 := by unfold n q; omega
  by_cases hl : 3*n ≤ B
  · have := aligned_bound (n := n) (k := (B-3*n)/30) (by omega) (by unfold n; omega)
      (by unfold n; omega) h₂ h₆ h₁₈ (by omega) (by omega) hc
    omega
  omega

end IMark.Long.Bands.Ten
