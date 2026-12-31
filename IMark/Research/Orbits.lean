import IMark.Research.ScaledStars

/-!
# The exact row criterion for a dilated subtraction pair

For every residue `r` modulo `k`, the heaps `r+k*i` see normalized
subtractions `u,v` and a sampled Boolean blocking sequence. All four
layers on all rows are necessary and sufficient. For a factor coprime
to six, common factors of `r` and `k` can be cancelled exactly.
-/

namespace IMark.Long.Scaling

variable {k u v r a c d b : Nat} {B p : Nat → Bool}

def row (u v k r j i : Nat) : Bool := Rank.block (k*u) (k*v) j (r+k*i)

private theorem restrict_track (hv : u < v) (hb : a ≤ k*b) (r : Nat)
    (hp : Rank.Tracks (k*u) (k*v) a B p) :
    Rank.Tracks u v b (fun i => B (r+k*i)) (fun i => p (r+k*i)) := by
  intro n hn
  have h := Nat.mul_le_mul_left k hn
  rw [Nat.mul_add] at h
  have hs (x : Nat) (hx : x ≤ n) : r+k*n-k*x = r+k*(n-x) := by
    rw [Nat.add_sub_assoc (Nat.mul_le_mul_left k hx), Nat.mul_sub_left_distrib]
  dsimp only
  rw [hp _ (by omega), hs _ (by omega), hs _ (by omega)]

theorem sync_of_rows (hv : u < v) (hk : 0 < k)
    (hs : ∀ r, r < k → Rank.Sync u v c (fun i => B (r+k*i))) :
    Rank.Sync (k*u) (k*v) (k*c+(k-1)) B := by
  intro a p q hp hq m hm
  let b := (a+k-1)/k
  have hdiv := Nat.div_add_mod (a+k-1) k
  have hmod := Nat.mod_lt (a+k-1) hk
  have hb : a ≤ k*b := by unfold b; omega
  have hle : b+c ≤ m/k := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [Nat.mul_comm, Nat.mul_add]
    unfold b
    omega
  have he := hs (m%k) (Nat.mod_lt m hk) b _ _
    (restrict_track hv hb _ hp) (restrict_track hv hb _ hq) (m/k) hle
  rwa [Nat.mod_add_div] at he

theorem bound_of_rows (hu : 0 < u) (hv : u < v) (hk : 0 < k)
    (hs : ∀ j, j < 4 → ∀ r, r < k → Rank.Sync u v c (row u v k r j)) :
    PaperBound (k*u) (k*v) (4*(k*c+(k-1)+k*v)) := by
  apply Rank.of_layers (Nat.mul_pos hk hu) (Nat.mul_lt_mul_of_pos_left hv hk)
    (c := k*c+(k-1)+k*v) (by omega)
  intro j hj a p q hp hq m hm
  exact sync_of_rows hv hk (B := Rank.block (k*u) (k*v) j)
    (c := c) (hs j hj) a p q hp hq m (by omega)

theorem rows_iff (hu : 0 < u) (hv : u < v) (hk : 0 < k) :
    (∃ C, PaperBound (k*u) (k*v) C) ↔
    ∃ c, ∀ j, j < 4 → ∀ r, r < k → Rank.Sync u v c (row u v k r j) := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨2*(k*v)+C, ?_⟩
    intro j _ r _
    exact sync_stride hu hv hk r (Rank.to_layer (Nat.mul_pos hk hu)
      (Nat.mul_lt_mul_of_pos_left hv hk) hC j)
  rintro ⟨c, hc⟩
  exact ⟨_, bound_of_rows hu hv hk hc⟩

theorem block_scale (hk : Nat.Coprime k 6) (u v j m : Nat) :
    Rank.block (k*u) (k*v) j (k*m) = Rank.block u v j m := by
  simp [Rank.block, value_scale hk, divValues_scale hk]

theorem row_cancel (hk : Nat.Coprime k 6) (u v d r j : Nat) :
    row u v (k*d) (k*r) j = row u v d r j := by
  funext i
  simp only [row, Nat.mul_assoc, ← Nat.mul_add, block_scale hk]

private theorem divisor_unit (hk : Nat.Coprime k 6) (hd : d ∣ k) : Nat.Coprime d 6 := by
  apply Nat.eq_one_of_dvd_one
  have hg := Nat.dvd_gcd (Nat.dvd_trans (Nat.gcd_dvd_left d 6) hd) (Nat.gcd_dvd_right d 6)
  rw [show Nat.gcd k 6 = 1 from hk] at hg
  exact hg

/-- For a unit factor it suffices to test the rows with reduced fractions
`r/d` at every divisor `d` of the factor. The row `0/1` is the original
game. -/
theorem primitive_iff (hu : 0 < u) (hv : u < v) (hk : 0 < k) (hc : Nat.Coprime k 6) :
    (∃ C, PaperBound (k*u) (k*v) C) ↔
    ∃ c, ∀ j, j < 4 → ∀ d, d ∣ k → ∀ r, r < d → Nat.Coprime r d →
      Rank.Sync u v c (row u v d r j) := by
  rw [rows_iff hu hv hk]
  constructor
  · rintro ⟨c, h⟩
    refine ⟨c, ?_⟩
    intro j hj d hd r hr _
    obtain ⟨g, he⟩ := hd
    rw [Nat.mul_comm] at he
    have hg := divisor_unit hc (d := g) ⟨d, he⟩
    have hpos : 0 < g := by
      by_cases h : g = 0
      · simp [h] at he
        omega
      omega
    rw [← row_cancel hg u v d r j, ← he]
    exact h j hj _ (by rw [he]; exact Nat.mul_lt_mul_of_pos_left hr hpos)
  rintro ⟨c, h⟩
  refine ⟨c, ?_⟩
  intro j hj r hr
  let g := Nat.gcd r k
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right r hk
  have hg : g ∣ k := Nat.gcd_dvd_right r k
  have hr' : g*(r/g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left r k)
  have hk' : g*(k/g) = k := Nat.mul_div_cancel' hg
  have hlt : r/g < k/g := (Nat.mul_lt_mul_left hpos).mp (by rwa [hr', hk'])
  have hd : k/g ∣ k := ⟨g, by rw [Nat.mul_comm]; exact hk'.symm⟩
  have he := h j hj _ hd _ hlt (Nat.coprime_div_gcd_div_gcd hpos)
  rwa [← row_cancel (divisor_unit hc hg), hr', hk'] at he

/-! ## Exact division permutes the residue classes for a unit scale -/

/-- The local position of a division opportunity, modulo `d`. -/
def carry (k d r : Nat) := (d - (k*r)%d)%d

/-- The residue row containing the exact quotient. -/
def parent (k d r : Nat) := (r+k*carry k d r)/d

theorem division_phase (hc : Nat.Coprime k 6) (hd : d = 2 ∨ d = 3) (r i : Nat) :
    d ∣ r+k*i ↔ i%d = carry k d r := by
  have h₂ : ¬ 2 ∣ k := by
    intro h
    have := Nat.dvd_gcd h (by decide : 2 ∣ 6)
    rw [show Nat.gcd k 6 = 1 from hc] at this
    omega
  have h₃ : ¬ 3 ∣ k := by
    intro h
    have := Nat.dvd_gcd h (by decide : 3 ∣ 6)
    rw [show Nat.gcd k 6 = 1 from hc] at this
    omega
  unfold carry
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod k i, Nat.mul_mod k r]
  rcases hd with rfl | rfl
  · rw [show k%2 = 1 by omega]
    omega
  have ht : k%3 = 1 ∨ k%3 = 2 := by omega
  rcases ht with ht | ht <;> rw [ht] <;> omega

/-- Once a division is legal the local coordinate is simply divided
with rounding down. The destination row is independent of that coordinate. -/
theorem row_quotient (hc : Nat.Coprime k 6) (hd : d = 2 ∨ d = 3)
    {i : Nat} (he : d ∣ r+k*i) :
    (r+k*i)/d = parent k d r + k*(i/d) := by
  have hp := (division_phase hc hd r i).mp he
  have h : r+k*i = r+k*carry k d r + d*(k*(i/d)) := by
    calc
      r+k*i = r+k*(i%d + d*(i/d)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [hp, Nat.mul_add, Nat.mul_left_comm k d, Nat.add_assoc]
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < d)]
  rfl

theorem parent_eq (hc : Nat.Coprime k 6) (hd : d = 2 ∨ d = 3) (r : Nat) :
    d * parent k d r = r+k*carry k d r := by
  have h : carry k d r < d := Nat.mod_lt _ (by omega)
  exact Nat.mul_div_cancel' ((division_phase hc hd _ _).mpr (Nat.mod_eq_of_lt h))

theorem parent_lt (hc : Nat.Coprime k 6) (hd : d = 2 ∨ d = 3) (hr : r < k) :
    parent k d r < k := by
  have ht : carry k d r < d := Nat.mod_lt _ (by omega)
  have he := Nat.mul_le_mul_left k ht
  change k*(carry k d r + 1) ≤ k*d at he
  rw [Nat.mul_succ] at he
  apply (Nat.mul_lt_mul_left (by omega : 0 < d)).mp
  rw [parent_eq hc hd r, Nat.mul_comm d k]
  omega

/-- These two identities exhibit inverse permutations of the rows
`0, ..., k-1` without any choice of modular inverse. -/
theorem inverse_rows (hc : Nat.Coprime k 6) (hd : d = 2 ∨ d = 3) (hr : r < k) :
    (d * parent k d r)%k = r ∧ parent k d ((d*r)%k) = r := by
  constructor
  · rw [parent_eq hc hd r, Nat.add_mod, Nat.mul_mod_right, Nat.add_zero,
      Nat.mod_mod, Nat.mod_eq_of_lt hr]
  have hpos : 0 < d := by omega
  have ht : (d*r)/k < d := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr
    (Nat.mul_lt_mul_of_pos_left hr hpos)
  have he : d ∣ (d*r)%k + k*((d*r)/k) := ⟨r, Nat.mod_add_div _ _⟩
  have hx := row_quotient hc hd he
  rw [Nat.mod_add_div, Nat.mul_div_cancel_left r hpos,
    Nat.div_eq_of_lt ht, Nat.mul_zero, Nat.add_zero] at hx
  exact hx.symm

end IMark.Long.Scaling
