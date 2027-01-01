import IMark.Research.PulseModel
import IMark.Research.GrowthSamples
import IMark.Research.Neighbours23

/-!
# Extending exact copies of the opening

At a seed the second heap after the centre is losing in game one,
the first in game two. Together with an aligned half-row seed this
fixes the first four positive outcomes. Agreement of the two parents
through length L fixes the next row through length 2*L.
-/

namespace IMark.Long.Pulse

open Tracks Rank GrowthSquare

variable {u x y i j K L m N : Nat}

def Seed (u x : Nat) := Z u (x+(3-u))
def Copy (u L x : Nat) := ∀ t, 1 ≤ t → t ≤ L → (Z u (x+t) ↔ Z u t)

theorem Copy.shorter (h : Copy u L x) (le : K ≤ L) : Copy u K x :=
  fun t lo up => h t lo (Nat.le_trans up le)

private theorem base14 (hx : 6 ∣ x) (a : Seed 1 x) (b : Seed 1 (x/2)) :
    Copy 1 4 x := by
  change value 1 4 (x+2) = 0 at a
  change value 1 4 (x/2+2) = 0 at b
  have s : ¬ Z 1 (x+1) := by
    rw [show x+1 = x+2-1 by omega]
    exact sub_u_ne (by decide) (by omega) a
  have t : ¬ Z 1 (x+3) := add_u_ne (by decide) a
  have r : ¬ Z 1 (x+4) := fun h => quotient_ne (Or.inl rfl) (by omega : 0 < x/2+2)
    (by rwa [show 2*(x/2+2) = x+4 by omega]) b
  intro t0 lo up
  rcases (by omega : t0 = 1 ∨ t0 = 2 ∨ t0 = 3 ∨ t0 = 4) with rfl|rfl|rfl|rfl
  · exact iff_of_false s (by decide +kernel)
  · exact iff_of_true a (by decide +kernel)
  · exact iff_of_false t (by decide +kernel)
  exact iff_of_false r (by decide +kernel)

private theorem base23 (hx : 6 ∣ x) (a : Seed 2 x) (b : Seed 2 (x/2)) :
    Copy 2 4 x := by
  change value 2 3 (x+1) = 0 at a
  change value 2 3 (x/2+1) = 0 at b
  have s : ¬ Z 2 (x+2) := fun h => quotient_ne (Or.inl rfl) (by omega : 0 < x/2+1)
    (by rwa [show 2*(x/2+1) = x+2 by omega]) b
  have t : ¬ Z 2 (x+3) := add_u_ne (by decide) a
  have r : ¬ Z 2 (x+4) := add_v_ne (by decide) a
  intro t0 lo up
  rcases (by omega : t0 = 1 ∨ t0 = 2 ∨ t0 = 3 ∨ t0 = 4) with rfl|rfl|rfl|rfl
  · exact iff_of_true a (by decide +kernel)
  · exact iff_of_false s (by decide +kernel)
  · exact iff_of_false t (by decide +kernel)
  exact iff_of_false r (by decide +kernel)

theorem base (g : u = 1 ∨ u = 2) (hx : 6 ∣ x)
    (a : Seed u x) (b : Seed u (x/2)) : Copy u 4 x := by
  rcases g with rfl|rfl
  · exact base14 hx a b
  exact base23 hx a b

private theorem zero (g : u = 1 ∨ u = 2) (h : 4 ≤ x) :
    Z u x ↔ ¬ Z u (x-(5-u)) ∧ ¬ Z u (x-u) ∧
      (2 ∣ x → ¬ Z u (x/2)) ∧ (3 ∣ x → ¬ Z u (x/3)) := by
  have hz := real_zero_iff (u := u) (v := 5-u) (by omega) (by omega)
    (by omega : 5-u ≤ x)
  constructor
  · intro z
    obtain ⟨a,b,_⟩ := hz.mp z
    exact ⟨a,b,fun hd => quotient_ne (.inl rfl) (by omega) (by rwa [show 2*(x/2) = x by omega]),
      fun hd => quotient_ne (.inr rfl) (by omega) (by rwa [show 3*(x/3) = x by omega])⟩
  · rintro ⟨a,b,c,d⟩
    apply hz.mpr
    exact ⟨a,b,fun miss => (gate_cases miss).elim (fun e => c e.1 e.2) (fun e => d e.1 e.2)⟩

theorem extend (g : u = 1 ∨ u = 2) (hx : 6 ∣ x) (start : Copy u 4 x)
    (half : Copy u L (x/2)) (third : Copy u L (x/3)) : Copy u (2*L) x := by
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro lo up
    by_cases small : t ≤ 4
    · exact start t lo small
    rw [zero g (show 4 ≤ x+t by omega),zero g (show 4 ≤ t by omega),
      show x+t-(5-u) = x+(t-(5-u)) by omega,show x+t-u = x+(t-u) by omega,
      ih (t-(5-u)) (by omega) (by omega) (by omega),
      ih (t-u) (by omega) (by omega) (by omega),
      show 2 ∣ x+t ↔ 2 ∣ t by omega,show 3 ∣ x+t ↔ 3 ∣ t by omega,
      show (x+t)/2 = x/2+t/2 by omega,show (x+t)/3 = x/3+t/3 by omega,
      half (t/2) (by omega) (by omega),third (t/3) (by omega) (by omega)]

private theorem pair (g : u = 1 ∨ u = 2) (hx : 0 < x)
    (all : Everywhere (Seed u) x N) (hi : i+1 < N) (hj : j+1 < N) :
    Copy u 4 (place x (i+1) (j+1)) := by
  apply base g (aligned hx i j).1 (all _ _ hi hj)
  rw [up_two, Nat.mul_div_cancel_left _ (by decide)]
  exact all i (j+1) (by omega) hj

theorem grow (g : u = 1 ∨ u = 2) (hx : 0 < x) (all : Everywhere (Seed u) x N)
    (hi : K < i) (hj : K < j) (ui : i < N) (uj : j < N) :
    Copy u (4*2^K) (place x i j) := by
  induction K generalizing i j with
  | zero =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact pair g hx all ui uj
  | succ K ih =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (4*2^K)]
    apply extend g (aligned hx i j).1 (pair g hx all ui uj)
    · rw [up_two,Nat.mul_div_cancel_left _ (by decide)]
      exact ih (by omega) (by omega) (by omega) uj
    rw [up_three,Nat.mul_div_cancel_left _ (by decide)]
    exact ih (by omega) (by omega) ui (by omega)

theorem move (x i j m n : Nat) :
    place (place x i j) m n = place x (m+i) (n+j) := by
  unfold place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

theorem copies (g : u = 1 ∨ u = 2) (h : Thick (Seed u)) (L : Nat) :
    Thick (Copy u L) := by
  intro N
  obtain ⟨x,hx,all⟩ := h (N+L+1)
  refine ⟨place x (L+1) (L+1),pos hx _ _,?_⟩
  intro i j hi hj
  rw [move]
  have extra : L < 2^L := Nat.lt_pow_self (by decide)
  exact (grow (K := L) g hx all (by omega) (by omega) (by omega) (by omega)).shorter
    (by omega)

end IMark.Long.Pulse
