import IMark.Research.SparseWaves
import IMark.Research.Waves14Book

/-!
# The 131-position inheritance certificate for arbitrary outcome tails

This is a second interpretation of the clauses in Waves14Clause.
As in Waves14Sound the truth variables read exact quotient positions.
Here they use an arbitrary sequence Z. All quotients that require
a recurrence are at least B, since their divisor is at most 81.
The certificate itself is shared with the original game.
-/

namespace IMark.Long.SparseWaves.RayCode14

variable {Z : Nat → Prop} {B x : Nat}

structure Tail (Z : Nat → Prop) (B : Nat) : Prop where
  large : 200 ≤ B
  rule : ∀ n, B ≤ n → (Z n ↔ Free 1 4 Z n)
  off : ∀ n, B ≤ n → 5 ∣ n → ¬ Z n

namespace Certificate

open Rank.Transfer.Check Waves14.Local
open scoped Classical

private abbrev Hit (Z : Nat → Prop) (n d i : Nat) : Prop := d ∣ n+i ∧ Z ((n+i)/d)

private noncomputable def env (Z : Nat → Prop) (n a : Nat) : Bool :=
  if a < 11000 then decide (Hit Z n ((a-1)/131) ((a-1)%131))
  else decide ((a-11000)/97 ∣ n + (a-11000)%97)

variable {n d i j s : Nat}

private theorem env_P (hd : d ≤ 81) (hi : i < 131) :
    env Z n (P d i) = decide (Hit Z n d i) := by
  unfold env P
  rw [ite_eq_left (by omega), show (1+131*d+i-1)/131 = d by omega,
    show (1+131*d+i-1)%131 = i by omega]

private theorem env_A (hp : 0 < d) (hd : d ≤ 96) (i : Nat) :
    env Z n (A d i) = decide (d ∣ n+i) := by
  have hm := Nat.mod_lt i hp
  unfold env A
  rw [ite_eq_right (by omega), show (11000+97*d+i%d-11000)/97 = d by omega,
    show (11000+97*d+i%d-11000)%97 = i%d by omega]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero,
    Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem large (hn : 81*B ≤ n) (hd : 0 < d) (hu : d ≤ 81) (i : Nat) :
    B ≤ (n+i)/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  have := Nat.mul_le_mul_left B hu
  omega

private theorem exclude (t : Tail Z B) (hn : 81*B ≤ n) (base : 5 ∣ n)
    (hi : 5 ∣ i) (hs : small d) : ¬ Hit Z n d i := by
  rintro ⟨e,q⟩
  have hd : 0 < d ∧ d ≤ 81 ∧ Nat.Coprime 5 d := by
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  apply t.off _ (large hn hd.1 hd.2.1 _) _ q
  apply hd.2.2.dvd_of_dvd_mul_left
  rw [Nat.mul_div_cancel' e]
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

private theorem before_forbidden (t : Tail Z B) (hn : 81*B ≤ n)
    (hu : d ≤ 81) (hd : 0 < d) (hz : Hit Z n d i)
    (hs : s = 1 ∨ s = 4) (hh : s*d ≤ i) : ¬ Hit Z n d (i-s*d) := by
  intro q
  have f := (t.rule _ (large hn hd hu i)).mp hz.2
  rw [(earlier hd hz.1 hh).2] at f
  rcases hs with rfl | rfl
  · exact f.1 q.2
  · exact f.2.1 q.2

private theorem child_forbidden (t : Tail Z B) (hn : 81*B ≤ n)
    (hu : d ≤ 81) (hd : 0 < d) (hz : Hit Z n d i)
    (he : j = 2 ∨ j = 3) : ¬ Hit Z n (j*d) i := by
  rintro ⟨hx,hy⟩
  rw [Nat.mul_comm j d] at hx hy
  have hq := Nat.dvd_div_of_mul_dvd hx
  rw [← Nat.div_div_eq_div_mul] at hy
  have f := (t.rule _ (large hn hd hu i)).mp hz.2
  rcases he with rfl | rfl
  · exact f.2.2.1 hq hy
  · exact f.2.2.2 hq hy

private theorem exposed (t : Tail Z B) (hn : 81*B ≤ n)
    (hu : d ≤ 81) (hd : 0 < d) (hh : 4*d ≤ i) (hx : d ∣ n+i)
    (hz : ¬Hit Z n d i) (h₁ : ¬Hit Z n d (i-d)) (h₄ : ¬Hit Z n d (i-4*d)) :
    Hit Z n (2*d) i ∨ Hit Z n (3*d) i := by
  have ha := earlier (s := 1) hd hx (by omega)
  rw [Nat.one_mul] at ha
  have hb := earlier hd hx hh
  apply Classical.byContradiction
  intro miss
  apply hz
  refine ⟨hx,(t.rule _ (large hn hd hu i)).mpr ⟨?_,?_,?_,?_⟩⟩
  · rw [ha.2,Nat.add_sub_cancel]
    exact fun p => h₁ ⟨ha.1,p⟩
  · rw [hb.2,Nat.add_sub_cancel]
    exact fun p => h₄ ⟨hb.1,p⟩
  · intro h z
    apply miss
    left
    unfold Hit
    rw [Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul]
    exact ⟨Nat.mul_dvd_of_dvd_div hx h,z⟩
  · intro h z
    apply miss
    right
    unfold Hit
    rw [Nat.mul_comm 3 d, ← Nat.div_div_eq_div_mul]
    exact ⟨Nat.mul_dvd_of_dvd_div hx h,z⟩

private theorem occupancy_ok (n d : Nat) : Holds (env Z n) (occupancy d) := by
  unfold occupancy
  split
  · rename_i h
    have hlist (xs : List Nat) : Holds (env Z n) (disj xs) ↔ xs.any (env Z n) = true := by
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

private theorem unique_ok (n d i j : Nat) : Holds (env Z n) (unique d i j) := by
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

private theorem nested_ok (n d i j : Nat) : Holds (env Z n) (nested d i j) := by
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

private theorem truth_ok (t : Tail Z B) (hn : 81*B ≤ n) (base : 5 ∣ n)
    (d i j : Nat) : Holds (env Z n) (truth d i j) := by
  unfold truth
  split
  · rename_i h
    obtain ⟨hd,hu,hi⟩ := h
    have e := env_P (Z := Z) (n := n) hu hi
    have a := env_A (Z := Z) (n := n) hd (by omega) i
    dsimp only
    split
    · rw [holds_union, holds_neg, holds_pos, e, a, decide_eq_false_iff_not, decide_eq_true_eq]
      exact Classical.or_iff_not_imp_left.mpr fun h => (Classical.byContradiction h).1
    · split
      · rename_i ht
        rw [holds_neg,e,decide_eq_false_iff_not]
        exact exclude t hn base ht.1 ht.2
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P hu (by omega),
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit Z n d i
        · right
          simpa using before_forbidden t hn hu (s := 1) hd hz (by decide) (by omega)
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P hu (by omega),
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit Z n d i
        · exact .inr (before_forbidden t hn hu hd hz (by decide) hm)
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P (by omega) hi,
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit Z n d i
        · exact .inr (child_forbidden t hn hu hd hz (by decide))
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        rw [holds_union,holds_neg,holds_neg,e,env_P (by omega) hi,
          decide_eq_false_iff_not, decide_eq_false_iff_not]
        by_cases hz : Hit Z n d i
        · exact .inr (child_forbidden t hn hu hd hz (by decide))
        · exact .inl hz
      · exact holds_top
    · split
      · rename_i hm
        simp only [exposure,holds_union,holds_neg,holds_pos,e,a,env_P (Z := Z) (n := n) hu
          (i := i-d) (by omega), env_P (Z := Z) (n := n) hu (i := i-4*d) (by omega),
          env_P (Z := Z) (n := n) (d := 2*d) (by omega) hi, env_P (Z := Z) (n := n) (d := 3*d)
          (by omega) hi, decide_eq_false_iff_not,decide_eq_true_eq]
        have h := exposed t hn hu hd hm.2
        grind
      · exact holds_top
    · split
      · rename_i hm
        simp only [exposure,holds_union,holds_neg,holds_pos,e,a,env_P (Z := Z) (n := n) hu
          (i := i-d) (by omega), env_P (Z := Z) (n := n) hu (i := i-4*d) (by omega),
          env_A (Z := Z) (n := n) (d := 2*d) (by omega) (by omega) i,
          env_A (Z := Z) (n := n) (d := 3*d) (by omega) (by omega) i,
          decide_eq_false_iff_not,decide_eq_true_eq]
        have h := exposed t hn hu hd hm.2
        unfold Hit at *
        grind
      · exact holds_top
    · exact holds_top
  · exact holds_top

/-- The two exceptional positions must each come from a division by 3.
The left exception uses a quotient two below the projected centre. The
right exception uses a quotient two above the centre five steps earlier. -/
private theorem inherit_exceptions (t : Tail Z B) (hn : 81*B ≤ n) (base : 5 ∣ n) :
    (Hit Z n 1 103 → Hit Z n 3 99) ∧ (Hit Z n 1 107 → Hit Z n 3 106) := by
  apply Classical.byContradiction
  intro he
  have e (j : Nat) : Holds (env Z n) (exception j) := by
    unfold exception
    have hdis : ¬ (Hit Z n 1 103 ∧ Hit Z n 1 107) := by
      rintro ⟨h₁,h₂⟩
      have f := (t.rule _ (large hn (by decide : 0 < 1) (by decide) 107)).mp h₂.2
      apply f.2.1
      rw [show (n+107)/1-4=(n+103)/1 by omega]
      exact h₁.2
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
  apply impossible (f := env Z n)
  intro r
  simp only [input]
  split
  · exact truth_ok t hn base _ _ _
  split
  · exact occupancy_ok _ _
  split
  · exact unique_ok _ _ _ _
  split
  · exact nested_ok _ _ _ _
  split
  · exact e _
  · exact holds_top

theorem at_center (t : Tail Z B) (hx : 82*B ≤ x) (hd : 5 ∣ x) :
    (Z (x-2) → 3 ∣ x ∧ Z (x/3-2)) ∧
    (Z (x+2) → 3 ∣ x-5 ∧ Z ((x-5)/3+2)) := by
  have := t.large
  have e := inherit_exceptions t (n := x-105) (by omega) (by omega)
  constructor
  · intro p
    obtain ⟨d,q⟩ := e.1 ⟨by simp,by rw [Nat.div_one,show x-105+103=x-2 by omega];exact p⟩
    exact ⟨by omega,by rwa [show x/3-2=(x-105+99)/3 by omega]⟩
  · intro p
    obtain ⟨d,q⟩ := e.2 ⟨by simp,by rw [Nat.div_one,show x-105+107=x+2 by omega];exact p⟩
    exact ⟨by omega,by rwa [show (x-5)/3+2=(x-105+106)/3 by omega]⟩

end Certificate

end IMark.Long.SparseWaves.RayCode14
