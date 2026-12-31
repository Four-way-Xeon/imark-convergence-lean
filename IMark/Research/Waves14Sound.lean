import IMark.Research.Waves14Book
import IMark.Research.Multiples

/-!
# Local source of exceptions for subtractions 1 and 4

An interval of 131 positions supplies a finite set of implications. The
only weight hypothesis is a lower bound of 24 at every fifth position.
No initial subtraction history or divisibility phase has to be guessed.
-/

namespace IMark.Long.Waves14.Local

open Rank.Transfer.Check Tracks OffsetGrid

private abbrev Hit (n d i : Nat) : Prop := d ∣ n+i ∧ value 1 4 ((n+i)/d) = 0

private def env (n a : Nat) : Bool :=
  if a < 11000 then decide (Hit n ((a-1)/131) ((a-1)%131))
  else decide ((a-11000)/97 ∣ n + (a-11000)%97)

variable {n d i j s : Nat}

private theorem env_P (hd : d ≤ 81) (hi : i < 131) :
    env n (P d i) = decide (Hit n d i) := by
  unfold env P
  rw [ite_eq_left (by omega), show (1+131*d+i-1)/131 = d by omega,
    show (1+131*d+i-1)%131 = i by omega]

private theorem env_A (hp : 0 < d) (hd : d ≤ 96) (i : Nat) :
    env n (A d i) = decide (d ∣ n+i) := by
  have hm := Nat.mod_lt i hp
  unfold env A
  rw [ite_eq_right (by omega), show (11000+97*d+i%d-11000)/97 = d by omega,
    show (11000+97*d+i%d-11000)%97 = i%d by omega]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero,
    Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem coeff (h : small d) : ∃ a b, d = 2^a * 3^b ∧ 2^a ≤ 24 ∧ d ≤ 24 := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,0,by decide⟩
  · exact ⟨1,0,by decide⟩
  · exact ⟨0,1,by decide⟩
  · exact ⟨2,0,by decide⟩
  · exact ⟨1,1,by decide⟩
  · exact ⟨3,0,by decide⟩
  · exact ⟨0,2,by decide⟩
  · exact ⟨2,1,by decide⟩
  · exact ⟨4,0,by decide⟩
  · exact ⟨1,2,by decide⟩
  · exact ⟨3,1,by decide⟩

private theorem high_excludes (hd : small d) (hw : 24 ≤ weight 1 4 (n+i)) :
    ¬ Hit n d i := by
  rintro ⟨hdv,hz⟩
  obtain ⟨a,b,he,h₁,h₂⟩ := coeff hd
  have h := Multiples.entry_bound hz a b
  rw [← Nat.mul_assoc, ← he, Nat.mul_div_cancel' hdv] at h
  omega

private theorem earlier (hd : 0 < d) (hx : d ∣ n+i) (hs : s*d ≤ i) :
    d ∣ n+(i-s*d) ∧ (n+i)/d = (n+(i-s*d))/d + s := by
  have he : n+(i-s*d)+s*d = n+i := by omega
  constructor
  · apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left d s)).mpr
    rwa [he]
  · calc
      _ = (n+(i-s*d)+s*d)/d := by rw [he]
      _ = _ := Nat.add_mul_div_right _ _ hd

private theorem before_forbidden (hd : 0 < d) (hz : Hit n d i)
    (hs : s = 1 ∨ s = 4) (hh : s*d ≤ i) : ¬ Hit n d (i-s*d) := by
  intro h
  have hx := hz.2
  rw [(earlier hd hz.1 hh).2] at hx
  rcases hs with rfl | rfl
  · exact add_u_ne (by decide) h.2 hx
  · exact add_v_ne (by decide) h.2 hx

private theorem child_forbidden (hn : 0 < n) (hd : 0 < d) (hz : Hit n d i)
    (he : j = 2 ∨ j = 3) : ¬ Hit n (j*d) i := by
  rintro ⟨hx,hy⟩
  rw [Nat.mul_comm j d] at hx hy
  have hq := Nat.dvd_div_of_mul_dvd hx
  have hp := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n+i) hz.1) hd
  rw [← Nat.div_div_eq_div_mul] at hy
  have ht := Nat.div_pos (Nat.le_of_dvd hp hq) (by omega : 0 < j)
  exact quotient_ne he ht (by rw [Nat.mul_div_cancel' hq]; exact hz.2) hy

private theorem exposed (hd : 0 < d) (hh : 4*d ≤ i) (hx : d ∣ n+i)
    (hz : ¬Hit n d i) (h₁ : ¬Hit n d (i-d)) (h₄ : ¬Hit n d (i-4*d)) :
    Hit n (2*d) i ∨ Hit n (3*d) i := by
  have ha := earlier (s := 1) hd hx (by omega)
  rw [Nat.one_mul] at ha
  have hb := earlier hd hx hh
  have hne : value 1 4 ((n+i)/d) ≠ 0 := fun z => hz ⟨hx,z⟩
  have hgate := gate_of_ne (by decide) (by decide) (by rw [hb.2]; exact Nat.le_add_left _ _) hne
    (by rw [hb.2,Nat.add_sub_cancel]; exact fun z => h₄ ⟨hb.1,z⟩)
    (by rw [ha.2,Nat.add_sub_cancel]; exact fun z => h₁ ⟨ha.1,z⟩)
  rcases gate_cases hgate with ⟨h,z⟩|⟨h,z⟩
  · left
    unfold Hit
    rw [Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
    exact ⟨Nat.mul_dvd_of_dvd_div hx h,z⟩
  · right
    unfold Hit
    rw [Nat.mul_comm 3 d, ← Nat.div_div_eq_div_mul]
    exact ⟨Nat.mul_dvd_of_dvd_div hx h,z⟩

private theorem occupancy_ok (n d : Nat) : Holds (env n) (occupancy d) := by
  unfold occupancy
  split
  · rename_i h
    have hlist (xs : List Nat) : Holds (env n) (disj xs) ↔ xs.any (env n) = true := by
      induction xs <;> simp_all [disj]
    have hr := Nat.mod_lt n h.1
    have hx : ∃ i, i < d ∧ d ∣ n+i := by
      by_cases he : n%d = 0
      · exact ⟨0,h.1,by simpa using Nat.dvd_of_mod_eq_zero he⟩
      refine ⟨d-n%d,by omega,?_⟩
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, show n%d+(d-n%d)=d by omega,
        Nat.mod_self]
    obtain ⟨i,hi,hd⟩ := hx
    rw [hlist, List.any_eq_true]
    exact ⟨A d i, List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,
      by rw [env_A h.1 h.2,decide_eq_true_eq];exact hd⟩
  · exact holds_top

private theorem unique_ok (n d i j : Nat) : Holds (env n) (unique d i j) := by
  unfold unique
  split
  · rename_i h
    have hp : 0 < d := by omega
    rw [holds_union, holds_neg, holds_neg, env_A hp h.1, env_A hp h.1,
      decide_eq_false_iff_not, decide_eq_false_iff_not]
    by_cases he : d ∣ n+i
    · right
      intro hf
      have := Nat.le_of_dvd (by omega : 0 < n+j-(n+i)) (Nat.dvd_sub hf he)
      omega
    · exact .inl he
  · exact holds_top

private theorem nested_ok (n d i j : Nat) : Holds (env n) (nested d i j) := by
  unfold nested
  split
  · rename_i h
    have hd := Nat.div_pos (Nat.le_of_dvd h.1 h.2.2.2) h.2.2.1
    have hu := Nat.div_le_self d j
    rw [holds_union, holds_neg, holds_pos, env_A h.1 h.2.1, env_A hd (by omega),
      decide_eq_false_iff_not, decide_eq_true_eq]
    by_cases he : d ∣ n+i
    · exact .inr (Nat.dvd_trans (Nat.div_dvd_of_dvd h.2.2.2) he)
    · exact .inl he
  · exact holds_top


private theorem truth_ok (hn : 0 < n)
    (hw : ∀ i, i < 131 → 5 ∣ i → 24 ≤ weight 1 4 (n+i))
    (d i j : Nat) : Holds (env n) (truth d i j) := by
  unfold truth
  split
  · rename_i h
    obtain ⟨hd,hu,hi⟩ := h
    have e := env_P (n := n) hu hi
    have a := env_A (n := n) hd (by omega) i
    dsimp only
    split
    · rw [holds_union, holds_neg, holds_pos, e, a, decide_eq_false_iff_not, decide_eq_true_eq]
      exact Classical.or_iff_not_imp_left.mpr fun h => (Classical.byContradiction h).1
    · split
      · rename_i ht
        rw [holds_neg,e,decide_eq_false_iff_not]
        exact high_excludes ht.2 (hw i hi ht.1)
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P hu (by omega),
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit n d i
        · right
          simpa using before_forbidden (s := 1) hd hz (by decide) (by omega)
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P hu (by omega),
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit n d i
        · exact .inr (before_forbidden hd hz (by decide) hm)
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P (by omega) hi,
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit n d i
        · exact .inr (child_forbidden hn hd hz (by decide))
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P (by omega) hi,
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit n d i
        · exact .inr (child_forbidden hn hd hz (by decide))
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        simp only [exposure,holds_union,holds_neg,holds_pos,e,a,env_P (n := n) hu
          (i := i-d) (by omega), env_P (n := n) hu (i := i-4*d) (by omega),
          env_P (n := n) (d := 2*d) (by omega) hi, env_P (n := n) (d := 3*d)
          (by omega) hi, decide_eq_false_iff_not,decide_eq_true_eq]
        have h := exposed (n := n) hd hm.2
        grind
      · exact holds_top
    · split
      · rename_i hm
        simp only [exposure,holds_union,holds_neg,holds_pos,e,a,env_P (n := n) hu
          (i := i-d) (by omega), env_P (n := n) hu (i := i-4*d) (by omega),
          env_A (n := n) (d := 2*d) (by omega) (by omega) i,
          env_A (n := n) (d := 3*d) (by omega) (by omega) i,
          decide_eq_false_iff_not,decide_eq_true_eq]
        have h := exposed (n := n) hd hm.2
        unfold Hit at *
        grind
      · exact holds_top
    · exact holds_top
  · exact holds_top

/-- The two exceptional positions must each come from a division by 3.
The left exception uses a quotient two below the projected centre. The
right exception uses a quotient two above the centre five steps earlier. -/
theorem inherit_exceptions (hn : 0 < n)
    (hw : ∀ i, i < 131 → 5 ∣ i → 24 ≤ weight 1 4 (n+i)) :
    (Hit n 1 103 → Hit n 3 99) ∧ (Hit n 1 107 → Hit n 3 106) := by
  apply Classical.byContradiction
  intro he
  have e (j : Nat) : Holds (env n) (exception j) := by
    unfold exception
    have hdis : ¬ (Hit n 1 103 ∧ Hit n 1 107) := by
      rintro ⟨h₁,h₂⟩
      have hv := add_v_ne (by decide : 0 < 4) h₁.2
      apply hv
      simpa [Nat.add_assoc] using h₂.2
    split
    · rw [holds_union,holds_pos,holds_pos,env_P (by decide) (by decide),
        env_P (by decide) (by decide),decide_eq_true_eq,decide_eq_true_eq]
      grind
    split
    · rw [holds_union,holds_neg,holds_neg,env_P (by decide) (by decide),
        env_P (by decide) (by decide),decide_eq_false_iff_not,decide_eq_false_iff_not]
      grind
    · rw [holds_union,holds_neg,holds_neg,env_P (by decide) (by decide),
        env_P (by decide) (by decide),decide_eq_false_iff_not,decide_eq_false_iff_not]
      grind
  apply impossible (f := env n)
  intro r
  simp only [input]
  split
  · exact truth_ok hn hw _ _ _
  split
  · exact occupancy_ok _ _
  split
  · exact unique_ok _ _ _ _
  split
  · exact nested_ok _ _ _ _
  split
  · exact e _
  · exact holds_top

end IMark.Long.Waves14.Local
