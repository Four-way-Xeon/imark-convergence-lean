import IMark.Research.ComplexityGap
import IMark.Research.SmoothDilation

/-!
# Bounded gaps from empty blocks at two independent scales

Fix b > 1. Compare, for the same positive prefix p, the blocks of
all completions by k or l digits, where k < l. A rule says that after
some threshold an empty k-block always gives an empty l-block.
The suffixes can start with zeroes.

A Boolean word with arbitrarily late hits has bounded gaps if and
only if it has one such rule in base two and one in base three. Neither
rule needs a specified difference l-k. The proof also gives an explicit
gap bound independent of the two differences.
-/

namespace IMark.Gaps

open IMark.Long.OffsetGrid

variable {B : Nat → Bool} {b k l A p W D e r m n C : Nat}

/-- A single implication between two fixed lengths, for all late prefixes. -/
def Expands (B : Nat → Bool) (b k l A : Nat) :=
  ∀ p, A < p → EmptyBlock B b p k → EmptyBlock B b p l

def ScaleRule (B : Nat → Bool) (b : Nat) := ∃ k l A, k < l ∧ Expands B b k l A

def Late (B : Nat → Bool) := ∀ a, ∃ n, a ≤ n ∧ B n = true

/-- A failure of every possible scale rule has witnesses arbitrarily late. -/
def Splits (B : Nat → Bool) (b : Nat) :=
  ∀ k l, k < l → ∀ A, ∃ p, A < p ∧ EmptyBlock B b p k ∧
    ∃ t, t < b^l ∧ B (b^l*p+t) = true

theorem not_rule_iff : ¬ ScaleRule B b ↔ Splits B b := by
  constructor
  · intro no k l lt A
    apply Classical.byContradiction
    intro bad
    refine no ⟨k,l,A,lt,?_⟩
    intro p hp gap t ht
    exact Bool.eq_false_iff.mpr fun e => bad ⟨p,hp,gap,t,ht,e⟩
  rintro split ⟨k,l,A,lt,h⟩
  obtain ⟨p,hp,gap,t,ht,yes⟩ := split _ _ lt A
  rw [h _ hp gap _ ht] at yes
  contradiction

private def Blank (B : Nat → Bool) (W p : Nat) := ∀ t < W, B (W*p+t) = false

private theorem blocks (hw : 0 < W) : Blank B (W*D) p ↔
    ∀ i, i < D → Blank B W (D*p+i) := by
  constructor
  · intro h i hi t ht
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc]
    have cap := Nat.mul_le_mul_left W hi
    rw [Nat.mul_succ] at cap
    exact h _ (by omega)
  intro h t ht
  have lt : t/W < D := (Nat.div_lt_iff_lt_mul hw).mpr (by rwa [Nat.mul_comm])
  have e := h _ lt _ (Nat.mod_lt t hw)
  rwa [Nat.mul_add,← Nat.mul_assoc,Nat.add_assoc,Nat.div_add_mod] at e

private theorem Expands.once (h : Expands B b k l A) (hb : 1 < b) (lt : k < l)
    (hp : A < p) (hw : 0 < W) (div : b^k ∣ W) (gap : Blank B W p) :
    Blank B (b^(l-k)*W) p := by
  obtain ⟨D,rfl⟩ := div
  have hd : 0 < D := Nat.pos_of_mul_pos_left hw
  rw [← Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt lt)]
  apply (blocks (Nat.pow_pos (by omega : 0 < b))).mpr
  intro i hi
  apply h
  · have := Nat.le_mul_of_pos_left p hd
    omega
  exact (blocks (Nat.pow_pos (by omega : 0 < b))).mp gap _ hi

private theorem Expands.enlarge (h : Expands B b k l A) (hb : 1 < b) (lt : k < l)
    (hp : A < p) (hw : 0 < W) (div : b^k ∣ W) (gap : Blank B W p)
    (step : l-k ∣ e) : Blank B (b^e*W) p := by
  obtain ⟨q,rfl⟩ := step
  induction q with
  | zero => simpa using gap
  | succ q ih =>
    rw [Nat.mul_succ,Nat.add_comm,Nat.pow_add,Nat.mul_assoc]
    exact h.once hb lt hp (Nat.mul_pos (Nat.pow_pos (by omega)) hw)
      (Nat.dvd_mul_left_of_dvd div _) ih

/-- One aligned empty block is enough for extinction. The initial
width may be any common multiple of the two small block widths. -/
theorem Expands.empty_tail (two : Expands B 2 k l A) (three : Expands B 3 m n C)
    (kl : k < l) (mn : m < n) (pa : A < p) (pc : C < p) (hw : 0 < W)
    (d₂ : 2^k ∣ W) (d₃ : 3^m ∣ W) (gap : ∀ t < W, B (W*p+t) = false) :
    ∃ L, ∀ x, L ≤ x → B x = false := by
  let e := (l-k)*(n-m)
  have he : 0 < e := Nat.mul_pos (by omega) (by omega)
  have all (d : Nat) (hd : Factor d) : Blank B (W*d^e) p := by
    induction hd with
    | one => simpa [Blank] using gap
    | @two d h ih =>
      rw [Nat.mul_pow,Nat.mul_left_comm]
      exact two.enlarge (by decide) kl pa (Nat.mul_pos hw (Nat.pow_pos h.pos))
        (Nat.dvd_mul_right_of_dvd d₂ _) ih (Nat.dvd_mul_right _ _)
    | @three d h ih =>
      rw [Nat.mul_pow,Nat.mul_left_comm]
      exact three.enlarge (by decide) mn pc (Nat.mul_pos hw (Nat.pow_pos h.pos))
        (Nat.dvd_mul_right_of_dvd d₃ _) ih (Nat.dvd_mul_left _ _)
  obtain ⟨L,cover⟩ := cover_powers he (by omega : 0 < p) hw
  refine ⟨L,?_⟩
  intro x hx
  obtain ⟨d,hd,lo,hi⟩ := cover x hx
  rw [Nat.mul_succ] at hi
  have h := all d hd (x-W*d^e*p) (by omega)
  rwa [Nat.add_sub_of_le lo] at h

private theorem bounded (hp : 0 < W)
    (all : ∀ p, A < p → ¬ Blank B W p) : Bounded B (W*(A+2)) := by
  intro a
  let p := a/W+A+1
  have large : A < p := by have := Nat.zero_le (a/W); unfold p; omega
  have first : a < W*p := by
    apply Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ a hp)
    exact Nat.mul_le_mul_left _ (by unfold p; omega)
  have last : W*p+W ≤ a+W*(A+2) := by
    unfold p
    rw [Nat.mul_succ,Nat.mul_add,Nat.mul_add W A]
    have := Nat.mul_div_le a W
    omega
  apply Classical.byContradiction
  intro no
  refine all p large ?_
  intro t ht
  exact Bool.eq_false_iff.mpr fun e => no ⟨W*p+t,by omega,by omega,e⟩

theorem Expands.bounded_of_late (two : Expands B 2 k l A) (three : Expands B 3 m n C)
    (kl : k < l) (mn : m < n) (late : Late B) :
    Bounded B (2^k*3^m*(max A C+2)) := by
  have pos : 0 < 2^k*3^m := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  apply bounded pos
  intro p hp miss
  obtain ⟨L,no⟩ := two.empty_tail three kl mn (by omega : A < p) (by omega) pos
    (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _) miss
  obtain ⟨x,le,yes⟩ := late L
  rw [no x le] at yes
  contradiction

theorem Bounded.scale_rule (h : Bounded B r) (hb : 1 < b) : ScaleRule B b := by
  refine ⟨r,r+1,0,by omega,?_⟩
  intro p _ miss
  obtain ⟨x,lo,hi,yes⟩ := h (b^r*p)
  have width : r < b^r := Nat.lt_pow_self hb
  have bad := miss (x-b^r*p) (by omega)
  rw [Nat.add_sub_of_le lo] at bad
  rw [bad] at yes
  contradiction

/-- A single rule suffices if there are no empty blocks along an
arithmetic progression of digit lengths at one fixed positive prefix. -/
theorem Expands.bounded_of_no_geometric (h : Expands B b k l A)
    (hb : 1 < b) (lt : k < l) (no : ¬ GeometricGaps B b) :
    Bounded B (b^k*(A+2)) := by
  have pos : 0 < b^k := Nat.pow_pos (by omega)
  apply bounded pos
  intro p hp gap
  apply no
  refine ⟨p,k,l-k,by omega,by omega,?_⟩
  intro t
  have step : l-k ∣ t*(l-k) := Nat.dvd_mul_left _ _
  have up := h.enlarge hb lt hp pos (Nat.dvd_refl _) gap step
  rw [Nat.mul_comm,← Nat.pow_add] at up
  exact up

theorem bounded_iff_one_rule (hb : 1 < b) :
    (∃ r, Bounded B r) ↔ ¬ GeometricGaps B b ∧ ScaleRule B b := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨fun miss => miss.unbounded hb r h,h.scale_rule hb⟩
  rintro ⟨no,k,l,A,lt,h⟩
  exact ⟨_,h.bounded_of_no_geometric hb lt no⟩

theorem bounded_iff_rules :
    (∃ r, Bounded B r) ↔ Late B ∧ ScaleRule B 2 ∧ ScaleRule B 3 := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨?_,h.scale_rule (by decide),h.scale_rule (by decide)⟩
    intro a
    obtain ⟨n,lo,_,yes⟩ := h a
    exact ⟨n,lo,yes⟩
  rintro ⟨late,⟨k,l,A,kl,two⟩,⟨m,n,C,mn,three⟩⟩
  exact ⟨_,two.bounded_of_late three kl mn late⟩

theorem Splits.late (h : Splits B b) (hb : 1 < b) : Late B := by
  intro A
  obtain ⟨p,lo,_,t,_,yes⟩ := h 0 1 (by decide) A
  have big := Nat.le_mul_of_pos_left p (Nat.pow_pos (n := 1) (by omega : 0 < b))
  exact ⟨_,by omega,yes⟩

/-- Exactly the intermediate case between bounded gaps and finitely
many hits. Both lengths and the threshold are universally quantified
after choosing a single one of the two bases. -/
theorem late_unbounded_iff_splits :
    (Late B ∧ ¬ ∃ r, Bounded B r) ↔ Splits B 2 ∨ Splits B 3 := by
  rw [bounded_iff_rules,← not_rule_iff,← not_rule_iff]
  constructor
  · rintro ⟨late,no⟩
    by_cases yes : ScaleRule B 2
    · exact .inr fun three => no ⟨late,yes,three⟩
    exact .inl yes
  rintro (two|three)
  · exact ⟨(not_rule_iff.mp two).late (by decide),fun e => two e.2.1⟩
  exact ⟨(not_rule_iff.mp three).late (by decide),fun e => three e.2.2⟩

end IMark.Gaps
