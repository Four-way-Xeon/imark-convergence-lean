import IMark.Research.SoloTower

/-! # Realizing a two-level separation certificate on a residue row -/
namespace IMark.Long.Scaling.Tower

open Machine

variable {u v d k a m r x y : Nat}

/-- The row avoids the divisor other than `d`. -/
def Avoid (d a : Nat) : Prop := (d = 2 → ¬ 3 ∣ a) ∧ (d = 3 → ¬ 2 ∣ a)

private theorem avoid_add (h : Solo k d) (ha : Avoid d a) (m : Nat) :
    Avoid d (a+k*m) := by
  unfold Avoid at *
  rcases h with ⟨rfl, hk, _⟩ | ⟨rfl, hk, _⟩ <;>
    have := Nat.dvd_mul_right_of_dvd hk m <;> omega

private theorem gate_only (h : Solo k d) (ha : Avoid d m) (hm : 0 < m) :
    Rank.block u v 0 m = true ↔ d ∣ m ∧ value u v (m/d) = 0 := by
  simp only [Rank.block, Nat.not_lt_zero, false_or, decide_eq_true_eq]
  constructor
  · intro hg
    have hc := Tracks.gate_cases hg
    unfold Avoid at ha
    rcases h with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · exact hc.resolve_right (fun hx => ha.1 rfl hx.1)
    exact hc.resolve_left (fun hx => ha.2 rfl hx.1)
  rintro ⟨hd, hz⟩
  have hr : d = 2 ∨ d = 3 := h.imp And.left And.left
  exact List.mem_map.mpr ⟨m/d, mem_divisions.mpr
    ⟨d, by simpa using hr, by omega, hm, hd, rfl⟩, hz⟩

private theorem unit_of_solo (h : Solo k d) : Nat.Coprime d k := by
  unfold Nat.Coprime
  rw [Nat.gcd_rec]
  rcases h with ⟨rfl, _, hd⟩ | ⟨rfl, _, hd⟩
  · rw [show k%2 = 1 by omega]
    decide
  have he : k%3 = 1 ∨ k%3 = 2 := by omega
  rcases he with he | he <;> rw [he] <;> decide

private theorem same_phase (hk : Nat.Coprime d k) (hr : d ∣ a+k*r)
    (hm : d ∣ a+k*m) : m%d = r%d := by
  have aux {i j : Nat} (hi : d ∣ a+k*i) (hj : d ∣ a+k*j) (hle : i ≤ j) :
      j%d = i%d := by
    have hs := Nat.dvd_sub hj hi
    rw [Nat.add_sub_add_left, ← Nat.mul_sub_left_distrib] at hs
    have hd := hk.dvd_of_dvd_mul_left hs
    obtain ⟨b, hb⟩ := hd
    rw [show j = i+d*b by omega, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
  rcases Nat.le_total m r with h | h
  · exact (aux hm hr h).symm
  exact aux hr hm h

private theorem index_eq (hd : d = 2 ∨ d = 3) (ht : m%d = r%d) :
    m = r%d + d*index d r m := by
  unfold index
  rcases hd with rfl | rfl <;> omega

/-- A checked table excludes a uniform bound for every scale and row
with the specified division phase modulo the square of the divisor. -/
theorem no_bound {book : Book} (hu : 0 < u) (hv : u < v)
    (h : Solo k d) (ha : Avoid d a) (h₀ : 0 < a) (h₁ : a < k)
    (hr : r < d*d) (hd : d*d ∣ a+k*r)
    (hc : check u v d r x y book = true) (c : Nat) : ¬ PaperBound (k*u) (k*v) c := by
  intro hC
  have hk : 0 < k := by omega
  have hcase : d = 2 ∨ d = 3 := h.imp And.left And.left
  have hpos : 0 < d := by omega
  have hcop := unit_of_solo h
  have hsq : Nat.Coprime (d*d) k := by
    simpa only [Nat.pow_two] using hcop.pow_left 2
  have hd₀ : d ∣ a+k*r := Nat.dvd_trans (by exact ⟨d, rfl⟩) hd
  have hd₁ : d ∣ a+k*(r%d) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
    rwa [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod] at hd₀
  let b := (a+k*(r%d))/d
  have hb : d*b = a+k*(r%d) := Nat.mul_div_cancel' hd₁
  have hbl : 0 < b := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he, Nat.mul_zero] at hb
    omega
  have hbr : b < k := by
    have hi := Nat.mul_le_mul_left k (show r%d+1 ≤ d from Nat.mod_lt _ hpos)
    rw [Nat.mul_succ] at hi
    apply (Nat.mul_lt_mul_left hpos).mp
    rw [hb, Nat.mul_comm d]
    omega
  have hab : Avoid d b := by
    have he := avoid_add h ha (r%d)
    rw [← hb] at he
    unfold Avoid at *
    rcases hcase with hd' | hd' <;> subst d <;> omega
  have had : Avoid d (d*a) := by
    unfold Avoid at *
    rcases hcase with hd' | hd' <;> subst d <;> omega
  have ht (m : Nat) (hm : m%d = r%d) : a+k*m = d*(b+k*index d r m) := by
    calc
      a+k*m = a+k*(r%d+d*index d r m) := by rw [← index_eq hcase hm]
      _ = _ := by rw [Nat.mul_add, Nat.mul_add, hb, Nat.mul_left_comm k d, Nat.add_assoc]
  have hs := sync_stride hu hv hk (d*a) (Rank.to_layer (Nat.mul_pos hk hu)
    (Nat.mul_lt_mul_of_pos_left hv hk) hC 0)
  apply obstruct (L := fun i => Rank.block (k*u) (k*v) 0 (a+k*i))
    (B := fun i => Rank.block (k*u) (k*v) 0 (b+k*i)) hu hv hcase hc _ _ _ _ _ hs
  · intro i
    rw [from_row hu hv h₁]
    apply Bool.eq_iff_iff.mpr
    rw [gate_only h (avoid_add h had _) (by have := Nat.mul_pos hpos h₀; omega),
      show d*a+k*(d*i) = d*(a+k*i) by rw [Nat.mul_add, Nat.mul_left_comm k d],
      Nat.mul_div_cancel_left _ hpos, decide_eq_true_eq]
    exact and_iff_right ⟨a+k*i, rfl⟩
  · intro i hi
    apply Bool.eq_false_iff.mpr
    intro he
    have hv' := (gate_only h (avoid_add h had _) (by have := Nat.mul_pos hpos h₀; omega)).mp he
    have he' := (Nat.dvd_add_iff_right (show d ∣ d*a from ⟨a, rfl⟩)).mpr hv'.1
    exact hi (hcop.dvd_of_dvd_mul_left he')
  · intro i
    by_cases hi : i%d = r%d
    · rw [ite_eq_left hi, from_row hu hv hbr]
      apply Bool.eq_iff_iff.mpr
      rw [gate_only h (avoid_add h ha _) (by omega), ht i hi,
        Nat.mul_div_cancel_left _ hpos, decide_eq_true_eq]
      exact and_iff_right ⟨_, rfl⟩
    rw [ite_eq_right hi]
    apply Bool.eq_false_iff.mpr
    intro he
    exact hi (same_phase hcop hd₀ ((gate_only h (avoid_add h ha _) (by omega)).mp he).1)
  intro i hi hg
  have hg' := (gate_only h (avoid_add h hab _) (by omega)).mp hg
  have hg'' : d*d ∣ a+k*i := by
    rw [ht i hi]
    exact Nat.mul_dvd_mul_left _ hg'.1
  exact (same_phase hsq hd hg'').trans (Nat.mod_eq_of_lt hr)

end IMark.Long.Scaling.Tower
