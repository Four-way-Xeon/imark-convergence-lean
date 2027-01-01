import IMark.Research.Transfer14RightTail
import IMark.Research.Transfer14LeftStepPull

/-!
# A single periodic position forces periods for all positive prefixes

In the second game the zero at heap one is enough. If it repeats
at 1+Dn for every n, the positive prefix of length L repeats at
every multiple of some period at most 6DL². The period can depend
on L. Any eventual periodicity on another positive sample then
extends back to the start of that sample.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthSquare (place)
open OffsetGrid (Unbounded)
open SamplePeriod (Tail)

variable {D L d t A p : Nat}

/-- The first positive outcome repeats with period D. -/
def RightAll (D : Nat) := ∀ n, Z (D*n+1)

/-- Periods for individual positive prefixes, with a common divisor
and a uniform quadratic growth estimate. -/
def PrefixBound (D : Nat) := ∀ L, 0 < L →
  ∃ p, 0 < p ∧ p ≤ 6*D*L^2 ∧ D ∣ p ∧ ∀ n, Same (p*n) 0 (L+1)

/-- One-sided Toeplitz property from the first positive heap. -/
def Toeplitz := ∀ t, 0 < t → ∃ p, 0 < p ∧ ∀ n, (Z (p*n+t) ↔ Z t)

private theorem first_hit : Z 1 := by decide +kernel

theorem RightAll.empty (h : RightAll D) (hd : 0 < D) : NoLeft D := by
  intro n hn
  have := Nat.mul_pos hd hn
  rw [show D*n-1 = D*n+1-2 by omega]
  exact Tracks.sub_u_ne (by decide) (by omega) (h n)

theorem RightAll.bounded (h : RightAll D) (hd : 0 < D) : ¬ Unbounded 2 3 := by
  intro high
  have period : Tail 2 3 D 1 0 1 := fun n _ => iff_of_true (h _) (h _)
  have ordinary := period.ordinary (.inr ⟨rfl,rfl⟩) high hd (by decide) (Nat.le_refl 0)
  exact (by simp : ¬ ((D*0+1)%5 = 2 ∨ (D*0+1)%5 = 3)) (ordinary.mp (h 0))

theorem RightAll.uniform (h : RightAll D) (hd : 0 < D) :
    PaperBound 2 3 (2*earlySpan D+689) :=
  (h.empty hd).early_linear hd (h.bounded hd)

theorem NoLeft.tight (h : NoLeft D) (hd : 0 < D) (bounded : ¬ Unbounded 2 3) :
    PrefixBound D := by
  intro L hl
  obtain ⟨i,lo,up⟩ := GrowthWeight.next_power (by decide : 1 < 2) hl
  obtain ⟨j,lo',up'⟩ := GrowthWeight.next_power (by decide : 1 < 3) hl
  let p := 2^i*3^j*D
  have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  refine ⟨p,Nat.mul_pos pos hd,?_,Nat.dvd_mul_left _ _,?_⟩
  · apply Nat.le_trans (Nat.mul_le_mul_right D (Nat.mul_le_mul up up'))
    rw [Nat.pow_two,show 6 = 2*3 by decide]
    exact Nat.le_of_eq (by ac_rfl)
  intro n t ht le
  by_cases empty : n = 0
  · simp [empty]
  have hn : 0 < n := by omega
  have hi : 1 ≤ i := by
    by_cases z : i = 0
    · subst i
      simp at lo
      omega
    omega
  have hj : 1 ≤ j := by
    by_cases z : j = 0
    · subst j
      simp at lo'
      omega
    omega
  have six : 6 ∣ 2^i*3^j := Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 hi) (Nat.pow_dvd_pow 3 hj)
  have right : Z (place (D*n) i j+1) := by
    obtain ⟨m,e⟩ := six
    have hm := Nat.pos_of_mul_pos_left (e ▸ pos : 0 < 6*m)
    unfold place
    rw [e,Nat.mul_assoc,Nat.mul_left_comm m D]
    exact h.right_six hd bounded (Nat.mul_pos hm hn)
  rw [Nat.zero_add,show p*n = place (D*n) i j by unfold p place; rw [Nat.mul_assoc]]
  exact ((h.bare hn).cut (2^i*3^j)).read_exact (Nat.mul_pos hd hn)
    (Nat.le_refl _) right ht (by omega) (by omega)

theorem RightAll.prefix (h : RightAll D) (hd : 0 < D) : PrefixBound D :=
  (h.empty hd).tight hd (h.bounded hd)

theorem PrefixBound.toeplitz (h : PrefixBound D) : Toeplitz := by
  intro t ht
  obtain ⟨p,pos,_,_,same⟩ := h t ht
  exact ⟨p,pos,fun n => by simpa only [Nat.zero_add] using same n t ht (by omega)⟩

theorem Toeplitz.first (h : Toeplitz) : ∃ D, 0 < D ∧ RightAll D := by
  obtain ⟨D,pos,same⟩ := h 1 (by decide)
  exact ⟨D,pos,fun n => (same n).mpr first_hit⟩

theorem toeplitz_iff : Toeplitz ↔ ∃ D, 0 < D ∧ RightAll D :=
  ⟨Toeplitz.first,fun ⟨_,pos,hit⟩ => (hit.prefix pos).toeplitz⟩

theorem toeplitz_iff_left : Toeplitz ↔
    (¬ Unbounded 2 3 ∧ ∃ D, 0 < D ∧ NoLeft D) := by
  constructor
  · intro h
    obtain ⟨D,pos,all⟩ := h.first
    exact ⟨all.bounded pos,D,pos,all.empty pos⟩
  rintro ⟨low,D,pos,empty⟩
  exact (empty.tight pos low).toeplitz

theorem Toeplitz.uniform (h : Toeplitz) : ∃ c, PaperBound 2 3 c := by
  obtain ⟨_,hd,all⟩ := h.first
  exact ⟨_,all.uniform hd⟩

/-- The two positions to be compared have a common return. The
translation also preserves their sample indices modulo the period. -/
theorem Toeplitz.remove_cutoff (h : Toeplitz) (ht : 0 < t)
    (tail : Tail 2 3 d t A p) : Tail 2 3 d t 0 p := by
  obtain ⟨D,pos,all⟩ := h.first
  intro n _
  obtain ⟨q,hq,_,_,same⟩ := all.prefix pos (d*(n+p)+t) (by omega)
  let k := q*A
  have later : A ≤ n+k := Nat.le_trans (Nat.le_mul_of_pos_left A hq) (by unfold k; omega)
  have room : d*n+t ≤ d*(n+p)+t := by rw [Nat.mul_add]; omega
  have old := same (d*A) (d*n+t) (by omega) (by omega)
  have new := same (d*A) (d*(n+p)+t) (by omega) (by omega)
  rw [Nat.zero_add] at old new
  have shift (m : Nat) : q*(d*A)+(d*m+t) = d*(m+k)+t := by
    unfold k
    rw [Nat.mul_left_comm q d,Nat.mul_add]
    omega
  rw [shift] at old new
  rw [show n+p+k = n+k+p by omega] at new
  exact new.symm.trans ((tail _ later).trans old)

end IMark.Long.Neighbours23.Reverse
