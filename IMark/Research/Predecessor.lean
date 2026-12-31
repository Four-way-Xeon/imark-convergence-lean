import IMark.Research.UnitProof
import IMark.Research.Tracks

/-!
# A checker for bounded affine predecessors of zero heaps

Fix an unknown large heap `x`. The Boolean variables record either
a residue of `x` or a zero at an exact quotient `(x-t)/d`. This allows
one proof to handle every possible remainder of the unknown heap.

The resulting predecessor is again a zero. Its displacement from
the original heap after scaling is an explicit small multiple of five.
-/

namespace IMark.Long.Predecessor

open ResidueHits Tracks

structure Spec where
  u : Nat
  v : Nat
  start : Nat
  scale : Nat
  lag : Nat

def Earlier (g : Spec) (x : Nat) : Prop :=
  ∃ i j t m, 0 < m ∧ m < x ∧ 2^i * 3^j ≤ g.scale ∧ 5*t ≤ g.lag ∧
    x = (2^i * 3^j)*m + 5*t ∧ value g.u g.v m = 0

def QuotientZero (g : Spec) (x d t : Nat) : Prop :=
  t < x ∧ d ∣ x-t ∧ value g.u g.v ((x-t)/d) = 0

private def bit (g : Spec) (x : Nat) (p : Point) : Prop :=
  if p.b % 2 = 0 then QuotientZero g x p.a (p.b/2) else x % p.a = p.b/2

private def meaning (g : Spec) (x : Nat) (l : Literal) : Prop :=
  if l.positive then bit g x l.p else ¬ bit g x l.p

private def heap (d t : Nat) (sign : Bool) : Literal := ⟨⟨d, 2*t⟩, sign⟩
private def rem (d t : Nat) (sign : Bool) : Literal := ⟨⟨d, 2*t+1⟩, sign⟩

variable {g : Spec} {x a b d t r q : Nat} {c : Clause}

private theorem opposite (l : Literal) (h : meaning g x l) : ¬meaning g x l.flip := by
  cases he : l.positive <;> simp_all [Literal.flip, meaning]

private theorem heap_pos :
    meaning g x (heap d t true) ↔ QuotientZero g x d t := by
  simp [meaning, bit, heap]

private theorem heap_neg :
    meaning g x (heap d t false) ↔ ¬ QuotientZero g x d t := by
  simp [meaning, bit, heap]

private theorem rem_pos : meaning g x (rem d t true) ↔ x%d = t := by
  simp [meaning, bit, rem, show (2*t+1)%2 = 1 by omega, show (2*t+1)/2 = t by omega]

private theorem rem_neg : meaning g x (rem d t false) ↔ x%d ≠ t := by
  simp [meaning, bit, rem, show (2*t+1)%2 = 1 by omega, show (2*t+1)/2 = t by omega]

private theorem cons {l : Literal} :
    UnitProof.Holds (meaning g x) (l::c) ↔ meaning g x l ∨ UnitProof.Holds (meaning g x) c := by
  simp [UnitProof.Holds]

private theorem nil : ¬ UnitProof.Holds (meaning g x) [] := by simp [UnitProof.Holds]

/-! ## Arithmetic clauses -/

theorem split_two (hd : 0 < d) (he : x%d = r) :
    x%(2*d) = r ∨ x%(2*d) = r+d := by
  let n := x%(2*d)
  have hm : n%d = r := (Nat.mod_mod_of_dvd x (Nat.dvd_mul_left d 2)).trans he
  have hu : n < 2*d := Nat.mod_lt _ (by omega)
  have hl : n/d < 2 := (Nat.div_lt_iff_lt_mul hd).mpr hu
  have := Nat.zero_le (n/d)
  have ht := Nat.mod_add_div n d
  change n = r ∨ n = r+d
  rcases (show n/d = 0 ∨ n/d = 1 by omega) with h | h <;> rw [h] at ht <;> omega

theorem split_three (hd : 0 < d) (he : x%d = r) :
    x%(3*d) = r ∨ x%(3*d) = r+d ∨ x%(3*d) = r+2*d := by
  let n := x%(3*d)
  have hm : n%d = r := (Nat.mod_mod_of_dvd x (Nat.dvd_mul_left d 3)).trans he
  have hu : n < 3*d := Nat.mod_lt _ (by omega)
  have hl : n/d < 3 := (Nat.div_lt_iff_lt_mul hd).mpr hu
  have := Nat.zero_le (n/d)
  have ht := Nat.mod_add_div n d
  change n = r ∨ n = r+d ∨ n = r+2*d
  rcases (show n/d = 0 ∨ n/d = 1 ∨ n/d = 2 by omega) with h | h | h <;>
    rw [h] at ht <;> omega

theorem up (he : x%(q*d) = t) : x%d = t%d := by
  rw [← he, Nat.mod_mod_of_dvd x (Nat.dvd_mul_left d q)]

theorem divides_of_rem (he : x%d = t%d) : d ∣ x-t := by
  by_cases ht : t ≤ x
  · have hx := Nat.mod_add_div x d
    have hy := Nat.mod_add_div t d
    exact ⟨x/d - t/d, by rw [Nat.mul_sub_left_distrib]; omega⟩
  · rw [Nat.sub_eq_zero_of_le (by omega : x ≤ t)]
    exact Nat.dvd_zero _

theorem rem_of_divides (ht : t < x) (hd : d ∣ x-t) : x%d = t%d := by
  obtain ⟨a, ha⟩ := hd
  rw [show x = d*a + t by omega, Nat.mul_add_mod]

private theorem earlier_of_zero (hn : ¬ Earlier g x)
    {i j : Nat} (hd : d = 2^i * 3^j)
    (hscale : d ≤ g.scale) (hlag : t ≤ g.lag) (ht : 5 ∣ t) (hh : 1 < d ∨ 0 < t) :
    ¬ QuotientZero g x d t := by
  rintro ⟨hl, hm, hz⟩
  have hd' : 0 < d := by rw [hd]; exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have he := Nat.mul_div_cancel' hm
  have hpos : 0 < (x-t)/d := by
    by_cases hp : (x-t)/d = 0
    · rw [hp, Nat.mul_zero] at he
      omega
    · exact Nat.pos_of_ne_zero hp
  have hlt : (x-t)/d < x := by
    rcases hh with h | h
    · have := Nat.mul_le_mul_right ((x-t)/d) (show 2 ≤ d by omega)
      omega
    · have := Nat.mul_le_mul_right ((x-t)/d) (show 1 ≤ d by omega)
      omega
  apply hn
  exact ⟨i, j, t/5, (x-t)/d, hpos, hlt, hd ▸ hscale, by omega, by rw [← hd]; omega, hz⟩

/-! ## Game clauses -/

theorem edge_sub (hu : 0 < g.u) (hv : g.u < g.v) (hd : 0 < d)
    (hr : r = g.u ∨ r = g.v) (hp : QuotientZero g x d t) :
    ¬ QuotientZero g x d (t+d*r) := by
  rintro ⟨hl, _, hz⟩
  have he : r ≤ (x-t)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  rw [← Nat.sub_sub, Nat.sub_mul_div] at hz
  rcases hr with rfl | rfl
  · exact sub_u_ne hu he hp.2.2 hz
  · exact sub_v_ne (by omega) he hp.2.2 hz

theorem edge_div (hd : 0 < d) (hr : r = 2 ∨ r = 3) (hp : QuotientZero g x d t) :
    ¬ QuotientZero g x (d*r) t := by
  rintro ⟨hl, ht, hz⟩
  have he := Nat.mul_div_cancel' ht
  have hq : 0 < (x-t)/(d*r) := by
    by_cases h : (x-t)/(d*r) = 0
    · rw [h, Nat.mul_zero] at he
      omega
    · exact Nat.pos_of_ne_zero h
  apply quotient_ne hr hq _ hz
  rw [Nat.mul_assoc] at he
  have hEq : (x-t)/d = r*((x-t)/(d*r)) := by
    calc
      _ = (d * (r * ((x-t)/(d*r)))) / d := congrArg (fun n => n/d) he.symm
      _ = _ := Nat.mul_div_cancel_left _ hd
  rw [← hEq]
  exact hp.2.2

private theorem child_sub (hd : d ∣ x-t) (hl : t+d*r < x)
    (hz : value g.u g.v ((x-t)/d-r) = 0) : QuotientZero g x d (t+d*r) := by
  refine ⟨hl, ?_, ?_⟩
  · rw [← Nat.sub_sub]
    exact Nat.dvd_sub hd (Nat.dvd_mul_right _ _)
  · rwa [← Nat.sub_sub, Nat.sub_mul_div]

private theorem child_div (hd : d ∣ x-t) (hl : t < x) (ht : r ∣ (x-t)/d)
    (hz : value g.u g.v ((x-t)/d/r) = 0) : QuotientZero g x (d*r) t := by
  refine ⟨hl, ?_, ?_⟩
  · have h := Nat.mul_dvd_mul (Nat.dvd_refl d) ht
    rwa [Nat.mul_div_cancel' hd] at h
  · rwa [← Nat.div_div_eq_div_mul]

theorem options (hu : 0 < g.u) (hv : g.u < g.v) (hd : 0 < d)
    (hl : t + d*g.v < x) (hm : d ∣ x-t) :
    QuotientZero g x d t ∨ QuotientZero g x d (t+d*g.u) ∨
      QuotientZero g x d (t+d*g.v) ∨ QuotientZero g x (d*2) t ∨ QuotientZero g x (d*3) t := by
  have he : g.v ≤ (x-t)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm]; omega)
  by_cases hz : value g.u g.v ((x-t)/d) = 0
  · exact Or.inl ⟨by omega, hm, hz⟩
  right
  by_cases h₁ : value g.u g.v ((x-t)/d-g.u) = 0
  · have := Nat.mul_le_mul_left d (Nat.le_of_lt hv)
    exact Or.inl (child_sub hm (by omega) h₁)
  right
  by_cases h₂ : value g.u g.v ((x-t)/d-g.v) = 0
  · exact Or.inl (child_sub hm hl h₂)
  right
  rcases gate_cases (gate_of_ne hu hv he hz h₂ h₁) with ⟨ht, hp⟩ | ⟨ht, hp⟩
  · exact Or.inl (child_div hm (by omega) ht hp)
  · exact Or.inr (child_div hm (by omega) ht hp)

/-! ## Decoding and checking original clauses

Tags 1 and 2 are the starting facts. Tags 3 through 7 split, project
or distinguish residue classes. Tag 8 prohibits an earlier zero under
the negation of the result. Tag 9 checks divisibility. Tag 10 expresses
the zero recurrence. The remaining four tags are exclusions along
individual legal moves.
-/

private def rule (g : Spec) (tag a b t : Nat) : Option Clause :=
  match tag with
  | 1 => some [rem 1 0 true]
  | 2 => some [heap 1 0 true]
  | 3 => if 0 < a then
      some [rem a b false, rem (2*a) b true, rem (2*a) (b+a) true] else none
  | 4 => if 0 < a then
      some [rem a b false, rem (3*a) b true, rem (3*a) (b+a) true, rem (3*a) (b+2*a) true]
      else none
  | 5 => some [rem a (b%a) true, rem (2*a) b false]
  | 6 => some [rem a (b%a) true, rem (3*a) b false]
  | 7 => if b ≠ t then some [rem a b false, rem a t false] else none
  | 8 => let d := 2^a * 3^b
         if d ≤ g.scale ∧ t ≤ g.lag ∧ 5 ∣ t ∧ (1 < d ∨ 0 < t) then
           some [heap d t false] else none
  | 9 => if b ∣ a then some [heap a t false, rem b (t%b) true] else none
  | 10 => let d := a*b
          if 0 < d ∧ t + d*g.v < g.start ∧ Nat.lcm a b = d then
            some [rem a (t%a) false, rem b (t%b) false, heap d t true,
              heap d (t+d*g.u) true, heap d (t+d*g.v) true,
              heap (d*2) t true, heap (d*3) t true] else none
  | 11 => if 0 < a then some [heap a t false, heap a (t+a*g.u) false] else none
  | 12 => if 0 < a then some [heap a t false, heap a (t+a*g.v) false] else none
  | 13 => if 0 < a then some [heap a t false, heap (a*2) t false] else none
  | 14 => if 0 < a then some [heap a t false, heap (a*3) t false] else none
  | _ => none

private theorem alternative {P Q : Prop} (h : P → Q) : ¬P ∨ Q := by
  by_cases hp : P
  · exact Or.inr (h hp)
  · exact Or.inl hp

private theorem rule_sound (hu : 0 < g.u) (hv : g.u < g.v)
    (hx : 0 < x) (hs : g.start ≤ x) (hz : value g.u g.v x = 0)
    (hn : ¬ Earlier g x) {tag : Nat} (h : rule g tag a b t = some c) :
    UnitProof.Holds (meaning g x) c := by
  unfold rule at h
  split at h
  · cases h
    simp [cons, rem_pos]
    left
    omega
  · cases h
    simp [cons, heap_pos, QuotientZero, hx, hz]
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact alternative (split_two hd)
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact alternative (split_three hd)
  · cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact Or.symm (alternative up)
  · cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact Or.symm (alternative up)
  · split at h <;> try contradiction
    cases h
    simp only [cons, nil, rem_neg, or_false]
    omega
  · dsimp only at h
    split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact earlier_of_zero hn (i := a) (j := b) rfl hd.1 hd.2.1 hd.2.2.1 hd.2.2.2
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, rem_pos, or_false]
    by_cases hq : QuotientZero g x a t
    · exact Or.inr (rem_of_divides hq.1 (Nat.dvd_trans hd hq.2.1))
    · exact Or.inl hq
  · dsimp only at h
    split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_pos, rem_neg, or_false]
    by_cases ha : x%a = t%a
    · right
      by_cases hb : x%b = t%b
      · right
        have hm := Nat.lcm_dvd (divides_of_rem ha) (divides_of_rem hb)
        rw [hd.2.2] at hm
        exact options hu hv hd.1 (Nat.lt_of_lt_of_le hd.2.1 hs) hm
      · exact Or.inl hb
    · exact Or.inl ha
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edge_sub hu hv hd (Or.inl rfl))
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edge_sub hu hv hd (Or.inr rfl))
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edge_div hd (Or.inl rfl))
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edge_div hd (Or.inr rfl))
  · contradiction

/-- References divisible by eight are reserved for learned clauses.
Each other reference carries a tag and three 15-bit fields. -/
private def input (g : Spec) (r : Nat) : Option Clause :=
  let n := r / 8
  let body := n / 16
  rule g (n%16) (body%32768) (body/32768%32768) (body/32768/32768)

def check (g : Spec) (steps : List Step) := UnitProof.check (input g) steps

theorem sound (hu : 0 < g.u) (hv : g.u < g.v) (hp : 0 < g.start)
    {steps : List Step} (h : check g steps = true)
    (hs : g.start ≤ x) (hz : value g.u g.v x = 0) : Earlier g x := by
  apply Classical.byContradiction
  intro hn
  exact UnitProof.sound (base := input g) (truth := meaning g x)
    (fun _ _ h' => rule_sound hu hv (by omega) hs hz hn h') opposite h

end IMark.Long.Predecessor
