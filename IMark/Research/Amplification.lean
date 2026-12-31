import IMark.Research.Predecessor

/-!
# Local consistency of a second trace in an empty quotient region

In the top row the candidate trace forbids zeros on one residue modulo
five. Every other row is actual play. The checker verifies that at the
target position one subtraction follower of the candidate is already
zero. Thus the extra restriction at that position does not change the
game update.
-/

namespace IMark.Long.Amplification

open Tracks ResidueHits

structure Config where
  u : Nat
  v : Nat
  start : Nat
  past : Nat
  future : Nat
  divisors : List Nat

def Config.game (g : Config) : Predecessor.Spec := ⟨g.u, g.v, g.start, 0, 0⟩

def Config.span (g : Config) := g.past + g.future

def WellFormed (g : Config) : Prop :=
  0 < g.u ∧ g.u < g.v ∧ g.span + g.v < g.start ∧ 5 ∣ g.future ∧ g.v ≤ g.past

structure Window where
  cfg : Config
  endAt : Nat
  candidate : Nat → Prop

/-- An offset t denotes the heap endAt - t. Only the already visited part
of the candidate row is used. -/
def Active (g : Config) (t : Nat) : Prop := g.future ≤ t ∧ t ≤ g.span

structure Model (m : Window) : Prop where
  valid : WellFormed m.cfg
  large : m.cfg.start ≤ m.endAt
  empty : ∀ d, d ∈ m.cfg.divisors → ∀ t, t ≤ m.cfg.span → 5 ∣ t →
    ¬Predecessor.QuotientZero m.cfg.game m.endAt d t
  silent : ∀ t, Active m.cfg t → 5 ∣ t → ¬m.candidate (m.endAt-t)
  other : ∀ t, Active m.cfg t → ¬5 ∣ t →
    (m.candidate (m.endAt-t) ↔
      ¬m.candidate (m.endAt-(t+m.cfg.v)) ∧
      ¬m.candidate (m.endAt-(t+m.cfg.u)) ∧
      0 ∉ divValues m.cfg.u m.cfg.v (m.endAt-t))

def Blocked (m : Window) : Prop :=
  m.candidate (m.endAt-(m.cfg.future + m.cfg.u)) ∨
    m.candidate (m.endAt-(m.cfg.future + m.cfg.v))

private def event (m : Window) (d t : Nat) : Prop :=
  if d = 1 then t < m.endAt ∧ m.candidate (m.endAt-t)
  else Predecessor.QuotientZero m.cfg.game m.endAt d t

private def bit (m : Window) (p : Point) : Prop :=
  if p.b % 2 = 0 then event m p.a (p.b/2) else m.endAt % p.a = p.b/2

private def meaning (m : Window) (l : Literal) : Prop :=
  if l.positive then bit m l.p else ¬ bit m l.p

private def heap (d t : Nat) (sign : Bool) : Literal := ⟨⟨d, 2*t⟩, sign⟩
private def rem (d t : Nat) (sign : Bool) : Literal := ⟨⟨d, 2*t+1⟩, sign⟩

variable {m : Window} {a b d t r q : Nat} {c : Clause}

private theorem opposite (l : Literal) (h : meaning m l) : ¬meaning m l.flip := by
  cases he : l.positive <;> simp_all [Literal.flip, meaning]

private theorem heap_pos :
    meaning m (heap d t true) ↔ event m d t := by
  simp [meaning, bit, heap]

private theorem heap_neg :
    meaning m (heap d t false) ↔ ¬ event m d t := by
  simp [meaning, bit, heap]

private theorem rem_pos : meaning m (rem d t true) ↔ m.endAt%d = t := by
  simp [meaning, bit, rem, show (2*t+1)%2 = 1 by omega, show (2*t+1)/2 = t by omega]

private theorem rem_neg : meaning m (rem d t false) ↔ m.endAt%d ≠ t := by
  simp [meaning, bit, rem, show (2*t+1)%2 = 1 by omega, show (2*t+1)/2 = t by omega]

private theorem cons {l : Literal} :
    UnitProof.Holds (meaning m) (l::c) ↔ meaning m l ∨ UnitProof.Holds (meaning m) c := by
  simp [UnitProof.Holds]

private theorem nil : ¬ UnitProof.Holds (meaning m) [] := by simp [UnitProof.Holds]


private theorem divides (he : event m d t) : m.endAt%d = t%d := by
  unfold event at he
  split at he
  · rename_i hd
    subst d
    omega
  · exact Predecessor.rem_of_divides he.1 he.2.1

private theorem candidate_info (h : Model m) (ha : Active m.cfg t)
    (he : event m 1 t) :
    ¬m.candidate (m.endAt-(t+m.cfg.v)) ∧
    ¬m.candidate (m.endAt-(t+m.cfg.u)) ∧
    0 ∉ divValues m.cfg.u m.cfg.v (m.endAt-t) := by
  simp only [event, ite_true] at he
  have hn : ¬5 ∣ t := fun hd => h.silent t ha hd he.2
  exact (h.other t ha hn).mp he.2

private theorem edgeSub (h : Model m) (hd : 0 < d)
    (ha : d = 1 → Active m.cfg t)
    (hr : r = m.cfg.u ∨ r = m.cfg.v) (he : event m d t) :
    ¬event m d (t+d*r) := by
  by_cases hp : d = 1
  · subst d
    obtain ⟨hv, hu, _⟩ := candidate_info h (ha rfl) he
    simp only [event, ite_true, Nat.one_mul]
    rintro ⟨_, hz⟩
    rcases hr with rfl | rfl
    · exact hu hz
    · exact hv hz
  · simp only [event, ite_eq_right hp] at he ⊢
    exact Predecessor.edge_sub h.valid.1 h.valid.2.1 hd hr he

private theorem edgeDiv (h : Model m) (hd : 0 < d) (ha : d = 1 → Active m.cfg t)
    (hr : r = 2 ∨ r = 3) (he : event m d t) : ¬event m (d*r) t := by
  have hne : d*r ≠ 1 := by rcases hr with rfl | rfl <;> omega
  simp only [event, ite_eq_right hne]
  by_cases hp : d = 1
  · subst d
    obtain ⟨_, _, hg⟩ := candidate_info h (ha rfl) he
    rw [Nat.one_mul]
    rintro ⟨hl, ht, hz⟩
    apply hg
    have hm : r ∈ [2,3] := by simp [hr]
    exact List.mem_map.mpr ⟨_, mem_divisions.mpr ⟨r, hm, by omega, by omega, ht, rfl⟩, hz⟩
  · simp only [event, ite_eq_right hp] at he
    exact Predecessor.edge_div hd hr he

private theorem options (h : Model m) (hd : 0 < d)
    (hl : t + d*m.cfg.v < m.cfg.start) (hm : d ∣ m.endAt-t)
    (ha : d = 1 → Active m.cfg t ∧ ¬ 5 ∣ t) :
    event m d t ∨ event m d (t+d*m.cfg.u) ∨ event m d (t+d*m.cfg.v) ∨
      event m (d*2) t ∨ event m (d*3) t := by
  have hs := h.large
  have hu := h.valid.1
  have hv := h.valid.2.1
  by_cases he : d = 1
  · subst d
    rw [Nat.one_mul] at hl
    obtain ⟨ht, hn⟩ := ha rfl
    have hs' := h.other t ht hn
    simp only [event, ite_true, Nat.one_mul, show (2 : Nat) ≠ 1 by decide,
      show (3 : Nat) ≠ 1 by decide, ite_false]
    by_cases hx : m.candidate (m.endAt-(t+m.cfg.u))
    · exact Or.inr (Or.inl ⟨by omega, hx⟩)
    by_cases hy : m.candidate (m.endAt-(t+m.cfg.v))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, hy⟩))
    by_cases hg : 0 ∈ divValues m.cfg.u m.cfg.v (m.endAt-t)
    · right; right; right
      rcases gate_cases hg with ⟨h₂, hz⟩ | ⟨h₃, hz⟩
      · exact Or.inl ⟨by omega, h₂, hz⟩
      · exact Or.inr ⟨by omega, h₃, hz⟩
    · exact Or.inl ⟨by omega, hs'.mpr ⟨hy, hx, hg⟩⟩
  · have h₂ : d*2 ≠ 1 := by omega
    have h₃ : d*3 ≠ 1 := by omega
    simp only [event, ite_eq_right he, ite_eq_right h₂, ite_eq_right h₃]
    exact Predecessor.options hu hv hd (Nat.lt_of_lt_of_le hl hs) hm

instance (g : Config) (t : Nat) : Decidable (Active g t) := by
  unfold Active
  infer_instance

private def rule (g : Config) (tag a b t : Nat) : Option Clause :=
  match tag with
  | 1 => some [rem 1 0 true]
  | 2 => some [heap 1 (g.future + g.u) false]
  | 3 => if 0 < a then
      some [rem a b false, rem (2*a) b true, rem (2*a) (b+a) true] else none
  | 4 => if 0 < a then
      some [rem a b false, rem (3*a) b true, rem (3*a) (b+a) true, rem (3*a) (b+2*a) true]
      else none
  | 5 => some [rem a (b%a) true, rem (2*a) b false]
  | 6 => some [rem a (b%a) true, rem (3*a) b false]
  | 7 => if b ≠ t then some [rem a b false, rem a t false] else none
  | 8 => if 5 ∣ t ∧ ((a = 1 ∧ Active g t) ∨
      (a ≠ 1 ∧ a ∈ g.divisors ∧ t ≤ g.span)) then some [heap a t false] else none
  | 9 => if b ∣ a then some [heap a t false, rem b (t%b) true] else none
  | 10 => let d := a*b
          if 0 < d ∧ t + d*g.v < g.start ∧ Nat.lcm a b = d ∧
              (d = 1 → Active g t ∧ ¬5 ∣ t) then
            some [rem a (t%a) false, rem b (t%b) false, heap d t true,
              heap d (t+d*g.u) true, heap d (t+d*g.v) true,
              heap (d*2) t true, heap (d*3) t true] else none
  | 11 => if 0 < a ∧ (a = 1 → Active g t) then some [heap a t false, heap a (t+a*g.u) false] else none
  | 12 => if 0 < a ∧ (a = 1 → Active g t) then some [heap a t false, heap a (t+a*g.v) false] else none
  | 13 => if 0 < a ∧ (a = 1 → Active g t) then some [heap a t false, heap (a*2) t false] else none
  | 14 => if 0 < a ∧ (a = 1 → Active g t) then some [heap a t false, heap (a*3) t false] else none
  | 15 => some [heap 1 (g.future + g.v) false]
  | _ => none

private theorem alternative {P Q : Prop} (h : P → Q) : ¬P ∨ Q := by
  by_cases hp : P
  · exact Or.inr (h hp)
  · exact Or.inl hp


private theorem rule_sound (hmodel : Model m) (hb : ¬Blocked m) {tag : Nat}
    (h : rule m.cfg tag a b t = some c) : UnitProof.Holds (meaning m) c := by
  unfold rule at h
  split at h
  · cases h
    simp [cons, rem_pos]
    left
    omega
  · cases h
    simp only [cons, nil, heap_neg, or_false, event, ite_true]
    exact fun hp => hb (Or.inl hp.2)
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact alternative (Predecessor.split_two hd)
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact alternative (Predecessor.split_three hd)
  · cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact Or.symm (alternative Predecessor.up)
  · cases h
    simp only [cons, nil, rem_pos, rem_neg, or_false]
    exact Or.symm (alternative Predecessor.up)
  · split at h <;> try contradiction
    cases h
    simp only [cons, nil, rem_neg, or_false]
    omega
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    rcases hd with ⟨h₅, ⟨rfl, ha⟩ | ⟨hne, ha, ht⟩⟩
    · simp only [event, ite_true]
      exact fun hp => hmodel.silent t ha h₅ hp.2
    · simp only [event, ite_eq_right hne]
      exact hmodel.empty _ ha t ht h₅
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, rem_pos, or_false]
    apply alternative
    intro he
    have ht := divides he
    rw [← Nat.mod_mod_of_dvd m.endAt hd, ht, Nat.mod_mod_of_dvd t hd]
  · dsimp only at h
    split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_pos, rem_neg, or_false]
    by_cases ha : m.endAt%a = t%a
    · right
      by_cases hb : m.endAt%b = t%b
      · right
        have hm := Nat.lcm_dvd (Predecessor.divides_of_rem ha) (Predecessor.divides_of_rem hb)
        rw [hd.2.2.1] at hm
        exact options hmodel hd.1 hd.2.1 hm hd.2.2.2
      · exact Or.inl hb
    · exact Or.inl ha
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edgeSub hmodel hd.1 hd.2 (Or.inl rfl))
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edgeSub hmodel hd.1 hd.2 (Or.inr rfl))
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edgeDiv hmodel hd.1 hd.2 (Or.inl rfl))
  · split at h <;> try contradiction
    rename_i hd
    cases h
    simp only [cons, nil, heap_neg, or_false]
    exact alternative (edgeDiv hmodel hd.1 hd.2 (Or.inr rfl))
  · cases h
    simp only [cons, nil, heap_neg, or_false, event, ite_true]
    exact fun hp => hb (Or.inr hp.2)
  · contradiction

private def input (g : Config) (r : Nat) : Option Clause :=
  let n := r / 8
  let body := n / 16
  rule g (n%16) (body%32768) (body/32768%32768) (body/32768/32768)

def check (g : Config) (steps : List Step) := UnitProof.check (input g) steps

def Safe (g : Config) : Prop :=
  ∀ m : Window, m.cfg = g → Model m → Blocked m

theorem sound {g : Config} {steps : List Step} (h : check g steps = true) : Safe g := by
  rintro m rfl hm
  apply Classical.byContradiction
  intro hb
  exact UnitProof.sound (base := input m.cfg) (truth := meaning m)
    (fun _ _ h' => rule_sound hm hb h') opposite h

end IMark.Long.Amplification
