import IMark.Research.Transfer14DelayGeometry

/-!
# Every delayed transition would satisfy the input clauses

The alternate one bit uses the alternate zero bit until the end of
the middle window. Thereafter it can be compared to the true one bit
using a common blocking word. None of the subtraction values of the
alternate track are supplied from the true game.
-/

namespace IMark.Long.Rank.Transfer.Delay

open Check
open IMark.Long.Rank.Transfer.Local.Model (nor_ok disj_ok)

variable {a b i n m k d e t : Nat} {f : Nat → Nat}

private theorem mex_hit (xs : List Nat) :
    mex xs = b ↔ ¬ mex xs < b ∧ b ∉ xs := by
  constructor
  · intro h
    exact ⟨by omega, by rw [← h]; exact mex_not_mem xs⟩
  · rintro ⟨h, he⟩
    have h' : ¬ b < mex xs := fun k => he (mem_of_lt_mex k)
    omega

private theorem divs (hn : 0 < n) :
    b ∈ divValues 1 4 n ↔ (seen 2 b n || seen 3 b n) = true := by
  simp only [seen, bit, G, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    divValues, List.mem_map, mem_divisions, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, ⟨d, hd, _, _, hdv, rfl⟩, hq⟩
    rcases hd with rfl|rfl <;> omega
  · rintro (⟨h,he⟩|⟨h,he⟩)
    · exact ⟨_,⟨2,Or.inl rfl,by omega,hn,h,rfl⟩,he⟩
    · exact ⟨_,⟨3,Or.inr rfl,by omega,hn,h,rfl⟩,he⟩

private theorem bit_law (hf : Follows 1 4 a f) (hb : b < 2) (hn : a+4 ≤ n) :
    bit b f n = !((b == 1 && bit 0 f n) || bit b f (n-1) || bit b f (n-4) ||
      (seen 2 b n || seen 3 b n)) := by
  have hh : f n = b ↔ ¬ f n < b ∧
      b ∉ f (n-4) :: f (n-1) :: divValues 1 4 n := by
    rw [hf n hn, mex_hit]
  have he : f n < b ↔ b = 1 ∧ f n = 0 := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [bit, decide_eq_true_eq, hh, List.mem_cons, divs (by omega : 0 < n),
    he, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  grind

private theorem active (hd : 0 < d) :
    seen d b (d*n) = bit b G n := by
  simp [seen, Nat.dvd_mul_right, Nat.mul_div_cancel_left _ hd]

private theorem quotient (hd : 0 < d) :
    seen (d*k) b (d*n) = seen k b n := by
  simp only [seen, Nat.mul_dvd_mul_iff_left hd, ← Nat.div_div_eq_div_mul,
    Nat.mul_div_cancel_left _ hd]

/-- Once the zero indicator is correct, the one indicator follows its
ordinary binary track. The seed may precede the first correct zero bit. -/
theorem ones_after (hf : Follows 1 4 a f) (ha : a ≤ t)
    (hz : ∀ i, t+4 ≤ i → bit 0 f i = bit 0 G i) :
    Tracks 1 4 t (block 1 4 1) (bit 1 f) := by
  intro i hi
  have hblock : block 1 4 1 i = (bit 0 G i || (seen 2 1 i || seen 3 1 i)) := by
    apply Bool.eq_iff_iff.mpr
    rw [block, decide_eq_true_eq, Bool.or_eq_true, ← divs (by omega), bit,
      decide_eq_true_eq]
    unfold G
    rw [show value 1 4 i < 1 ↔ value 1 4 i = 0 by omega]
  rw [bit_law hf (by decide) (by omega), hz i hi, hblock]
  simp only [beq_self_eq_true, Bool.true_and, Bool.or_assoc, Bool.or_left_comm, Bool.or_comm]

namespace Witness

variable (x : Witness)

private theorem low_active (hd : d ∈ inner) (hb : b < 2) (hi : i*scale d < 612)
    (hm : x.atBase d i = d*n) :
    x.env (src d b (i+4*period d)) = !(body d b i).any x.env := by
  have hs := in_inner hd
  have hp := (dims hs).1
  have ht : 4 ≤ n := by
    by_cases h : n < 4
    · have h' := Nat.mul_le_mul_left d (show n ≤ 3 by omega)
      have := inner_small hd
      have := x.size
      unfold atBase at hm
      omega
    · omega
  have guard (ys : List Nat) :
      (if period d > 1 then ys ++ [mark d i] else ys).any x.env = ys.any x.env := by
    split
    · rename_i he
      simp [x.env_mark hs he, hm, Nat.dvd_mul_right]
    · rfl
  simp only [body, guard]
  have hnow := x.env_now hs hb hi
  have hbefore := x.env_src hs hb hi (j := i+3*period d) (by omega)
  have hold := x.env_src hs hb hi (j := i) (by omega)
  have hdiv := x.parents_eq hd hb hi
  rw [hm, active hp] at hnow
  rw [x.at_prev hs, hm, show d*n-d = d*(n-1) by rw [Nat.mul_sub, Nat.mul_one],
    active hp] at hbefore
  rw [hm, show d*n-4*d = d*(n-4) by rw [Nat.mul_sub, Nat.mul_comm d 4],
    active hp] at hold
  rw [hm, quotient hp, quotient hp] at hdiv
  have hstep := bit_law (real_follows (u := 1) (v := 4) (by decide) (by decide) 0)
    hb (n := n) (by omega)
  rw [hnow]
  by_cases hb' : b = 0
  · rw [ite_eq_left hb']
    simp only [List.any_cons, hbefore, hold, hdiv]
    simpa only [G, hb', show (0 == 1) = false by rfl, Bool.false_and, Bool.false_or,
      Bool.or_assoc] using hstep
  · rw [ite_eq_right hb']
    have hz := x.env_now hs (b := 0) (by omega) hi
    rw [hm, active hp] at hz
    simp only [List.any_cons, hz, hbefore, hold, hdiv]
    simpa only [G, show b = 1 by omega, beq_self_eq_true, Bool.true_and,
      Bool.or_assoc] using hstep

private theorem truth_ok (d b i j : Nat) (hb : b < 2) : Holds x.env (truth d b i j) := by
  unfold truth
  split
  · rename_i hi
    simp only
    split
    · rename_i hd
      apply nor_ok
      by_cases h : d ∣ x.atBase d i
      · obtain ⟨n,hn⟩ := h
        exact x.low_active hd hb hi hn
      · have hs := in_inner hd
        have hp : 1 < period d := by
          by_cases e : period d ≤ 1
          · exact False.elim (h (x.active_of_period hs e))
          · omega
        rw [x.env_now hs hb hi]
        simp [seen, h, body, hp, x.env_mark hs hp]
    split
    · rename_i hd
      have hs := in_outer hd
      rw [holds_union, holds_neg, holds_neg, x.env_now hs hb hi,
        x.env_mark hs (outer_period hd)]
      by_cases h : d ∣ x.atBase d i <;> simp [seen,h]
    · exact holds_top
  · exact holds_top

private theorem phases_ok (e i j : Nat) : Holds x.env (phases e i j) := by
  unfold phases
  split
  · rename_i h
    obtain ⟨he,hi,hj⟩ := h
    rw [holds_union, holds_pos, holds_pos, x.env_phase he (by omega), x.env_phase he hj,
      decide_eq_true_eq, decide_eq_true_eq]
    by_cases h₀ : (x.B/36+i)%e = 0
    · right
      intro h₁
      have hl := Nat.dvd_of_mod_eq_zero h₀
      have hr := Nat.dvd_of_mod_eq_zero h₁
      have h' : e ∣ j-i := (Nat.dvd_add_iff_right hl).mpr
        (by rwa [show x.B/36+i+(j-i) = x.B/36+j by omega])
      have := Nat.le_of_dvd (by omega) h'
      omega
    · exact Or.inl h₀
  · exact holds_top

private theorem at_root (hb : b < 2) (hi : i < 612) :
    x.env (src 1 b (i+4)) = bit b G (x.B+i) := by
  have he := x.env_now (d := 1) (in_inner (by decide)) hb
    (i := i) (by change i*1 < 612; omega)
  rw [x.at_one] at he
  simpa [seen, show period 1 = 1 by rfl] using he

private theorem alt_at (hb : b < 2) (hi : i < 612) :
    x.env (alt b (i+4)) = bit b x.f (x.B+i) := by
  rw [x.env_alt hb (by omega), show x.B+(i+4)-4 = x.B+i by omega]

private theorem alternative_ok (b i j : Nat) : Holds x.env (alternative b i j) := by
  unfold alternative
  split
  · rename_i hh
    have hb : b < 2 := by omega
    have hi : i < 612 := by omega
    have ha := x.initialized
    have he := x.parents_eq (d := 1) (by decide) hb
      (i := i) (by change i*1 < 612; omega)
    rw [x.at_one] at he
    have ht := bit_law x.rule hb (n := x.B+i) (by omega)
    apply nor_ok
    rw [x.alt_at hb hi]
    have h₁ := x.env_alt hb (i := i+3) (by omega)
    have h₂ := x.env_alt hb (i := i) (by omega)
    rw [show x.B+(i+3)-4 = x.B+i-1 by omega] at h₁
    by_cases h : b = 0
    · simp only [ite_eq_left h, List.any_cons, he, h₁, h₂]
      simpa only [h, show (0 == 1) = false by rfl, Bool.false_and, Bool.false_or,
        Bool.or_assoc] using ht
    · have hz :
          x.env (if i < 324 then alt 0 (i+4) else src 1 0 (i+4)) = bit 0 x.f (x.B+i) := by
        split
        · exact x.alt_at (by decide) hi
        · rw [x.at_root (by decide) hi, x.after _ (by omega)]
      simp only [ite_eq_right h, List.any_cons, he, h₁, h₂, hz]
      simpa only [show b = 1 by omega, beq_self_eq_true, Bool.true_and, Bool.or_assoc] using ht
  · exact holds_top

private theorem merged_ok (i j : Nat) : Holds x.env (merged i j) := by
  unfold merged
  split
  · rename_i h
    have hi : i < 612 := by omega
    split <;> simp only [holds_union, holds_neg, holds_pos, x.at_root (b := 0) (by decide) hi,
      x.alt_at (b := 0) (by decide) hi, x.after (x.B+i) (by omega)] <;>
      cases bit 0 G (x.B+i) <;> decide
  · exact holds_top

private theorem discrepancy_ok (b i j : Nat) : Holds x.env (discrepancy b i j) := by
  unfold discrepancy
  split
  · rename_i h
    split <;> simp only [holds_union, holds_neg, holds_pos, x.at_root h.1 h.2,
      x.alt_at h.1 h.2, x.env_diff h.1 h.2, different] <;>
      cases bit b G (x.B+i) <;> cases bit b x.f (x.B+i) <;> decide
  · exact holds_top

private theorem alive (hp : Tracks 1 4 a (block 1 4 b) (bit b x.f))
    (hq : Tracks 1 4 a (block 1 4 b) (bit b G))
    (ha : a+3 ≤ x.B+i) (hi : 3 ≤ i) (hn : x.B+i ≤ n)
    (hne : bit b x.f n ≠ bit b G n) :
    x.different b i = true ∨ x.different b (i-1) = true ∨
      x.different b (i-2) = true ∨ x.different b (i-3) = true := by
  apply Classical.byContradiction
  intro he
  simp only [different, bne_iff_ne, not_or, Decidable.not_not] at he
  apply hne
  apply same_of_frame (b := x.B+i-3) (c := n) (Or.inl ⟨rfl,rfl⟩)
    hp hq (by omega) (by omega) _ n (Nat.le_refl _)
  simp only [frame, ↓reduceIte]
  rw [show x.B+i-3 = x.B+(i-3) by omega, show x.B+(i-3)+1 = x.B+(i-2) by omega,
    show x.B+(i-3)+2 = x.B+(i-1) by omega, show x.B+(i-3)+3 = x.B+i by omega,
    he.1, he.2.1, he.2.2.1, he.2.2.2]

private theorem live_ok (b i : Nat) : Holds x.env (live b i) := by
  unfold live
  split
  · rename_i h
    have hb : b < 2 := by omega
    have ha := x.initialized
    have hl := x.left
    have hr := x.late
    simp only [holds_union, holds_pos, x.env_diff hb (i := i) (by omega),
      x.env_diff hb (i := i-1) (by omega), x.env_diff hb (i := i-2) (by omega),
      x.env_diff hb (i := i-3) (by omega), or_assoc]
    rcases h with ⟨rfl,h₁,h₂⟩|⟨rfl,h₁,h₂⟩
    · exact x.alive (zero_tracks x.rule)
        (zero_tracks (real_follows (by decide) (by decide) x.start))
        (by omega) h₁ (by omega) x.before
    · have hp := ones_after (t := x.B+320) x.rule (by omega)
        (fun j hj => x.after j (by omega))
      have hq := ones_after (t := x.B+320)
        (real_follows (u := 1) (v := 4) (by decide) (by decide) 0)
        (by omega) (fun _ _ => rfl)
      exact x.alive hp hq (by omega) (by omega) (by omega) x.final
  · exact holds_top

private theorem central_ok : Holds x.env central := by
  have hl := x.left
  have hr := x.right
  rw [central, disj_ok, List.any_eq_true]
  refine ⟨diff 0 (288+(x.last-(x.B+288))), List.mem_map.mpr
    ⟨x.last-(x.B+288), List.mem_range.mpr (by omega), rfl⟩, ?_⟩
  rw [x.env_diff (by decide) (by omega), different, show x.B+(288+(x.last-(x.B+288))) =
    x.last by omega]
  exact bne_iff_ne.mpr x.before

theorem satisfies (u : Nat) : Holds x.env (input u) := by
  simp only [input]
  split
  · exact x.truth_ok _ _ _ _ (by omega)
  split
  · exact x.phases_ok _ _ _
  split
  · exact x.alternative_ok _ _ _
  split
  · exact x.merged_ok _ _
  split
  · exact x.discrepancy_ok _ _ _
  split
  · exact x.live_ok _ _
  split
  · exact x.central_ok
  · exact holds_top

end Witness

end IMark.Long.Rank.Transfer.Delay
