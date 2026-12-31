import IMark.Research.DoubleHigh

/-! # Uniform convergence for the coprime subtraction ratio 1 to 2 -/
namespace IMark.Long.Double

variable {k s j t a : Nat} {p q : Nat → Bool}

theorem Aligned.agree (h : Aligned k s) (ha : a+2*k ≤ s)
    (hp : Rank.Tracks k (2*k) a (Rank.block k (2*k) j) p)
    (hq : Rank.Tracks k (2*k) a (Rank.block k (2*k) j) q) (ht : 77 ≤ t) :
    p (s+k*t) = q (s+k*t) := by
  have he : main k s p 77 = main k s q 77 := by
    have hc : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
    rcases hc with rfl | rfl | hj
    · exact advance ha hp hq (h.zero ha hp hq) (by omega)
    · exact h.one ha hp hq
    · exact h.high ha hj hp hq
  have he' := advance ha hp hq he ht
  unfold main at he'
  rw [track_hit hp (by omega), track_hit hq (by omega), he']

private theorem phase (hk : Nat.Coprime k 6) (a : Nat) :
    ∃ t, t < 36 ∧ 36 ∣ a+k*t := by
  have hf : ∀ x y : Fin 36, ¬ 2 ∣ y.val → ¬ 3 ∣ y.val →
      ∃ t : Fin 36, (x.val + y.val*t.val)%36 = 0 := by decide +kernel
  have h₂ : ¬ 2 ∣ k := by
    intro hd
    have := Nat.dvd_gcd hd (by decide : 2 ∣ 6)
    rw [show Nat.gcd k 6 = 1 from hk] at this
    omega
  have h₃ : ¬ 3 ∣ k := by
    intro hd
    have := Nat.dvd_gcd hd (by decide : 3 ∣ 6)
    rw [show Nat.gcd k 6 = 1 from hk] at this
    omega
  obtain ⟨t, ht⟩ := hf ⟨a%36, by omega⟩ ⟨k%36, by omega⟩
    (by dsimp; omega) (by dsimp; omega)
  refine ⟨t.val, t.isLt, ?_⟩
  change (a%36 + k%36*t.val)%36 = 0 at ht
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, Nat.mod_mod] at ht
  exact ht

/-- Every target heap admits a suitable aligned origin at most 112
normalized steps behind it. -/
theorem layer (hk : 0 < k) (hc : Nat.Coprime k 6) (j : Nat) :
    Rank.Sync k (2*k) (124*k) (Rank.block k (2*k) j) := by
  intro a p q hp hq m hm
  let b := m-112*k
  have hb : a+12*k ≤ b := by unfold b; omega
  obtain ⟨r, hr, hd⟩ := phase hc b
  have hs : Aligned k (b+k*r) := ⟨hk, hc, by omega, hd⟩
  have he : b+k*r+k*(112-r) = m := by
    rw [Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (by omega : r ≤ 112)]
    unfold b
    omega
  have hh := hs.agree (by omega) hp hq (t := 112-r) (by omega)
  rwa [he] at hh

/-- A sufficient linear bound. The coefficient is not claimed optimal. -/
theorem bound (hk : 0 < k) (hc : Nat.Coprime k 6) :
    PaperBound k (2*k) (496*k) := by
  rw [show 496*k = 4*(124*k) by omega]
  exact Rank.of_layers hk (by omega) (by omega) (fun j _ => layer hk hc j)

end IMark.Long.Double
