import IMark.Research.ScaledSeven
import IMark.Research.ScaledNine

/-!
# Necessary conditions at small odd reduced sums

Divide both subtraction steps by their greatest common divisor. If the
sum of the resulting steps is odd and at most nine, convergence requires
that the common divisor be coprime to six and the reduced sum be at most
seven. At reduced sum three, coprimality is also sufficient.
-/

namespace IMark.Long.SmallOdd

variable {u v k c : Nat}

def reducedSum (u v : Nat) := (u+v) / Nat.gcd u v

theorem necessary_scaled (hu : 0 < u) (hv : u < v) (hk : 0 < k)
    (hodd : (u+v)%2 = 1) (hle : u+v ≤ 9) (hc : PaperBound (k*u) (k*v) c) :
    Nat.Coprime k 6 ∧ u+v ≤ 7 := by
  have hs : u+v = 3 ∨ u+v = 5 ∨ u+v = 7 ∨ u+v = 9 := by omega
  rcases hs with hp | hp | hp | hp
  · have h : PaperBound k (2*k) c := by
      rwa [show u = 1 by omega, show v = 2 by omega, Nat.mul_one, Nat.mul_comm k 2] at hc
    exact ⟨(Double.classification hk).mp ⟨c, h⟩, by omega⟩
  · have hn : ¬ (2 ∣ k ∨ 3 ∣ k) := fun hd => Scaling.nonunit_star hu hv hp hk hd c hc
    have hr : k%6 = 1 ∨ k%6 = 5 := by omega
    refine ⟨?_, by omega⟩
    unfold Nat.Coprime
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases hr with h | h <;> rw [h] <;> decide
  · exact ⟨Scaling.seven_unit hu hv hp hk hc, by omega⟩
  exact False.elim (Scaling.all_nine hu hv hp hk c hc)

private theorem reduce_steps (hu : 0 < u) (hv : u < v) :
    let g := Nat.gcd u v
    0 < g ∧ 0 < u/g ∧ u/g < v/g ∧ g*(u/g) = u ∧ g*(v/g) = v ∧
      reducedSum u v = u/g + v/g := by
  let g := Nat.gcd u v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left v hu
  have he : g*(u/g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v)
  have hf : g*(v/g) = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v)
  refine ⟨hg, ?_, (Nat.mul_lt_mul_left hg).mp (by rwa [he, hf]), he, hf, ?_⟩
  · exact (Nat.mul_pos_iff_of_pos_left hg).mp (by rwa [he])
  change (u+v)/g = u/g + v/g
  have hh : u+v = g*(u/g+v/g) := by rw [Nat.mul_add, he, hf]
  rw [hh, Nat.mul_div_cancel_left _ hg]

theorem necessary (hu : 0 < u) (hv : u < v) (hodd : reducedSum u v % 2 = 1)
    (hle : reducedSum u v ≤ 9) (hc : PaperBound u v c) :
    Nat.Coprime (Nat.gcd u v) 6 ∧ reducedSum u v ≤ 7 := by
  obtain ⟨hg, ha, hb, he, hf, hs⟩ := reduce_steps hu hv
  rw [hs] at hodd hle ⊢
  exact necessary_scaled ha hb hg hodd hle (c := c) (by rwa [he, hf])

theorem three (hu : 0 < u) (hv : u < v) (hs : reducedSum u v = 3) :
    (∃ c, PaperBound u v c) ↔ Nat.Coprime (Nat.gcd u v) 6 := by
  obtain ⟨hg, ha, hb, he, hf, hr⟩ := reduce_steps hu hv
  have h₁ : u / Nat.gcd u v = 1 := by omega
  have h₂ : v / Nat.gcd u v = 2 := by omega
  rw [h₁, Nat.mul_one] at he
  rw [h₂, Nat.mul_comm] at hf
  have ht := Double.classification hg
  rw [hf] at ht
  conv at ht => lhs; rw [he]
  exact ht

theorem nine (hu : 0 < u) (hv : u < v) (hs : reducedSum u v = 9) (c : Nat) :
    ¬ PaperBound u v c := by
  intro hc
  have := (necessary hu hv (by omega) (by omega) hc).2
  omega

end IMark.Long.SmallOdd
