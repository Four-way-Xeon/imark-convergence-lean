import IMark.Research.RayAligned

/-!
# Unconditional effective logarithmic slopes for both starred games

A lower logarithmic estimate with any additive constant implies an
explicit bound on arbitrary multiplicative intervals. For the two
certified slopes the only numerical inputs are the existing sample
certificates and the constants of the descent and packing theorems.
The thresholds are large. They need not be computed to use the bounds.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density

variable {u v p j N M w : Nat}

set_option exponentiation.threshold 3000 in
private theorem cutoff (g : Star u v) (N : Nat) (pos : 1 ≤ N)
    (none : ∀ x, N ≤ x → 5 ∣ x → value u v x ≠ 0) :
    ∃ b q : Nat, b ≤ 4*(3^3000*N) ∧ Linear u v q ∧ IntervalLower u v q b := by
  obtain ⟨b,q,D,s,_,early,hd,cap,hs,lin,shell⟩ := exact_of_absence g N pos none
  have bound : ShellLower u v q b D s := fun n hn => Nat.le_of_eq (shell n hn)
  exact ⟨b,q,early,lin,bound.intervals g hd cap hs⟩

/-- Remove the unknown additive constant uniformly in the requested
slope. The result also applies to moving windows. -/
theorem Lower.quantitative (h : Lower u v p) (g : Star u v) :
    IntervalLower u v (max 100 p) (3^(startExponent u p)) :=
  h.intervals_of_tail g (cutoff g)

theorem lower_iff_explicit (g : Star u v) :
    Lower u v p ↔ ∀ j N : Nat, 3^j ≤ N →
      p*j+5*count u v 0 N ≤ 2*N+7 + p*(startExponent u p+10) :=
  ⟨fun h => (h.quantitative g).explicit g, Lower.of_explicit⟩

theorem Lower.shifted (h : Lower u v p) (g : Star u v)
    (hn : 3^(startExponent u p+10+j) ≤ N) : p*j+5*count u v 0 N ≤ 2*N := by
  have high := (h.quantitative g).prefix g (by omega) hn
  have := Nat.mul_le_mul_right j (show p ≤ max 100 p by omega)
  omega

theorem Lower.moving (h : Lower u v p) (g : Star u v)
    (hm : 3^(startExponent u p) ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    p*j+5*count u v M w ≤ 2*w := by
  have high := (h.quantitative g).local (by omega)
    (Nat.le_trans (Nat.pow_pos (by decide)) hm) hm hw
  have := Nat.mul_le_mul_right j (show p ≤ max 100 p by omega)
  omega

private theorem enough14 : Lower 1 4 1000 := prefix1000
private theorem enough23 : Lower 2 3 1500 := prefix1500

theorem window1000 (hm : 3^8790000 ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    1000*j+5*count 1 4 M w ≤ 2*w :=
  enough14.moving (.inl ⟨rfl,rfl⟩)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show startExponent 1 1000 ≤ 8790000 by decide)) hm) hw

theorem window1500 (hm : 3^25875000 ≤ M) (hw : 3^(j+10)*M ≤ M+w) :
    1500*j+5*count 2 3 M w ≤ 2*w :=
  enough23.moving (.inr ⟨rfl,rfl⟩)
    (Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show startExponent 2 1500 ≤ 25875000 by decide)) hm) hw

theorem shifted1000 (hn : 3^(8790010+j) ≤ N) :
    1000*j+5*count 1 4 0 N ≤ 2*N :=
  enough14.shifted (.inl ⟨rfl,rfl⟩) hn

theorem shifted1500 (hn : 3^(25875010+j) ≤ N) :
    1500*j+5*count 2 3 0 N ≤ 2*N :=
  enough23.shifted (.inr ⟨rfl,rfl⟩) hn

theorem explicit1000 (hn : 3^j ≤ N) :
    1000*j+5*count 1 4 0 N ≤ 2*N+8790010000 :=
  (enough14.quantitative (.inl ⟨rfl,rfl⟩)).all_prefix
    (.inl ⟨rfl,rfl⟩) (by decide) hn

theorem explicit1500 (hn : 3^j ≤ N) :
    1500*j+5*count 2 3 0 N ≤ 2*N+38812515000 :=
  (enough23.quantitative (.inr ⟨rfl,rfl⟩)).all_prefix
    (.inr ⟨rfl,rfl⟩) (by decide) hn

end IMark.Long.OutcomeLoss.Direction
