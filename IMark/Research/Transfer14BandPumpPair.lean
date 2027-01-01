import IMark.Research.Transfer14BandPump

/-!
# Two sparse bands suffice without assuming any hit at the top

The prescribed half-row slots exclude all half-row centres. Under a
uniform bound the all-positive prediction therefore forces repeated
hits on the third row, via the track bound. A second sparse band, at
one sixth of the original scale, rules out those late hits. Only the
two sets of prescribed slots are needed in the final hypothesis.
-/

namespace IMark.Long.Train.Pump

open Tracks

variable {u v h L j c p k : Nat}

private theorem central14 {n : Nat} (hi : 9 ≤ n) (dv : 3 ∣ n)
    (a : value 1 4 (n-6) = 0) (b : value 1 4 (n-9) = 0) : value 1 4 n ≠ 0 := by
  intro z
  have a₁ := add_u_ne (by decide) a
  have a₄ := add_v_ne (by decide) a
  have b₁ := add_u_ne (by decide) b
  have x := sub_u_ne (by decide) (by omega) z
  have y := sub_v_ne (by decide) (by omega) z
  have d₁ := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) x
    (by rwa [show n-1-4 = n-6+1 by omega]) (by rwa [show n-1-1 = n-6+4 by omega]))
  have d₄ := gate_dvd (gate_of_ne (by decide) (by decide) (by omega) y
    (by rwa [show n-4-4 = n-9+1 by omega]) (by rwa [show n-4-1 = n-6+1 by omega]))
  omega

theorem half_dry (g : Rank.Star u v) (hh : 5 ≤ h) (band : Guard u v h L)
    (le : 10*j ≤ 10+5*L) : value u v (54*h+5*j) ≠ 0 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases (show j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 by omega) with r|r|r
    · apply central14 (by omega) (by omega)
      · rw [show 54*h+5*j-6 = 54*h+(54+5*j)-60 by omega]
        exact band _ (by omega) (by omega) (by simp [Slot]; omega)
      · rw [show 54*h+5*j-9 = 54*h+(51+5*j)-60 by omega]
        exact band _ (by omega) (by omega) (by simp [Slot]; omega)
    · intro z
      apply add_u_ne (by decide) z
      rw [show 54*h+5*j+1 = 54*h+(61+5*j)-60 by omega]
      exact band _ (by omega) (by omega) (by simp [Slot]; omega)
    · intro z
      apply sub_u_ne (by decide) (by omega) z
      rw [show 54*h+5*j-1 = 54*h+(59+5*j)-60 by omega]
      exact band _ (by omega) (by omega) (by simp [Slot]; omega)
  · intro z
    by_cases r : j%3 = 1
    · apply sub_u_ne (by decide) (by omega) z
      rw [show 54*h+5*j-2 = 54*h+(58+5*j)-60 by omega]
      exact band _ (by omega) (by omega) (by simp [Slot]; omega)
    apply add_u_ne (by decide) z
    rw [show 54*h+5*j+2 = 54*h+(62+5*j)-60 by omega]
    exact band _ (by omega) (by omega) (by simp [Slot]; omega)

private theorem half_free (g : Rank.Star u v) (hh : 5 ≤ h) (band : Guard u v h L)
    (le : j ≤ L) (d : 2 ∣ spot h j) : value u v (spot h j/2) ≠ 0 := by
  unfold spot at *
  rw [show (108*h+10+5*j)/2 = 54*h+5*(1+j/2) by omega]
  exact half_dry g hh band (by omega)

/-- In the absence of a half-row blocker, every sufficiently late
window of more than c−v steps in heap size needs a third-row hit. -/
theorem third_hit (g : Rank.Star u v) (hc : PaperBound u v c) (hh : 5 ≤ h)
    (band : Guard u v h L) (endAt : p+k ≤ L) (late : c ≤ 10+5*(p+k)) (wide : c < 5*k+v) :
    ∃ j, 0 < j ∧ j ≤ k ∧ 3 ∣ spot h (p+j) ∧ value u v (spot h (p+j)/3) = 0 := by
  have sum : u+v = 5 := by unfold Rank.Star at g; omega
  have cap : v ≤ 4 := by unfold Rank.Star at g; omega
  have eq (j : Nat) : spot h p+j*(u+v) = spot h (p+j) := by rw [sum]; unfold spot; omega
  apply Classical.byContradiction
  intro no
  have clear (j : Nat) (hj : 0 < j) (jk : j ≤ k) :
      0 ∉ divValues u v (spot h p+j*(u+v)) := by
    rw [eq]
    intro gate
    rcases gate_cases gate with ⟨d,z⟩|⟨d,z⟩
    · exact half_free g hh band (by omega) d z
    exact no ⟨j,hj,jk,d,z⟩
  have last : value u v (spot h p+k*(u+v)) ≠ 0 := by
    rw [eq]
    intro z
    exact Nat.not_lt_of_ge late (delay g hc hh band endAt z)
  have r := track_bound g.pos.1 g.pos.2 hc (by unfold spot; omega) clear last
  rw [sum,Nat.mul_comm] at r
  omega

/-- The original start is 324h. The two guards are centred at 162h
and 54h. Their lengths are measured in steps of five on the two
corresponding top rows, so the second length is one third as large. -/
theorem pair_bound (g : Rank.Star u v) (hc : PaperBound u v c) (hh : 5 ≤ h)
    (half : Guard u v (3*h) L) (sixth : Guard u v h (L/3)) :
    5*L < 4*c+20 := by
  apply Nat.lt_of_not_ge
  intro big
  let k := c/5+1
  have le : 3*k+k ≤ L := by unfold k; omega
  obtain ⟨j,lo,hi,d,z⟩ := third_hit g hc (p := 3*k) (k := k) (by omega) half le
    (by unfold k; omega) (by unfold k; omega)
  let t := (3*k+j+2)/3-2
  have eq : spot (3*h) (3*k+j)/3 = spot h t := by
    unfold spot at *
    unfold t k
    unfold k at *
    omega
  rw [eq] at z
  have ht : t ≤ L/3 := by unfold t; omega
  have late := delay g hc hh sixth ht z
  unfold t k at late
  omega

theorem no_bound_of_pairs (g : Rank.Star u v)
    (bands : ∀ N, ∃ h L, 5 ≤ h ∧ N ≤ L ∧ Guard u v (3*h) L ∧ Guard u v h (L/3)) :
    ¬ ∃ c, PaperBound u v c := by
  rintro ⟨c,hc⟩
  obtain ⟨_,_,hh,_,a,b⟩ := bands (c+4)
  have := pair_bound g hc hh a b
  omega

end IMark.Long.Train.Pump
