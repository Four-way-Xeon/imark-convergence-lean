import IMark.Research.Tracks
import IMark.Research.UnitProof

/-!
# A checker for finite affine covers by zero positions

Each propositional variable says that the heap `a*k+b` has value zero.
The integer `k` is arbitrary and never evaluated by the checker. Its
input is a list of clauses with hints for reverse unit propagation.

Every original clause is checked against the game rules or the negation
of the proposed cover. A learned clause is accepted only if assuming
all its literals false leads to a contradiction. The final clause must
be empty. Only the data, not the external search program, is used by
the correctness theorem.
-/

namespace IMark.Long.ResidueHits

open Tracks

structure Spec where
  u : Nat
  v : Nat
  residue : Nat
  lo : Nat
  hi : Nat
  extra : Nat
  slopes : List Nat

/-- Each permitted slope gives at most one possible parameter at a fixed heap. -/
def indices (s : Spec) (n : Nat) : List Nat :=
  s.slopes.map fun a => (2*n + a) / (2*a) - 1

def Hit (s : Spec) (k : Nat) : Prop :=
  ∃ n, s.lo * k ≤ n ∧ n ≤ s.hi * k + s.extra ∧
    n % 5 = s.residue ∧ value s.u s.v n = 0 ∧ k ∈ indices s n

def Point.atIndex (p : Point) (k : Nat) := p.a * k + p.b

def Point.sub (p : Point) (d : Nat) : Point := ⟨p.a, p.b - d⟩

def Point.div (p : Point) (d : Nat) : Point := ⟨p.a / d, p.b / d⟩

def Literal.TrueAt (s : Spec) (k : Nat) (l : Literal) : Prop :=
  if l.positive then value s.u s.v (l.p.atIndex k) = 0
  else value s.u s.v (l.p.atIndex k) ≠ 0

def Holds (s : Spec) (k : Nat) (c : Clause) : Prop :=
  ∃ l ∈ c, l.TrueAt s k

variable {s : Spec} {k d : Nat} {p q : Point} {l : Literal} {c : Clause}

private theorem flip_ne (h : l.TrueAt s k) : ¬l.flip.TrueAt s k := by
  unfold Literal.TrueAt Literal.flip at *
  cases he : l.positive <;> simp_all

private theorem holds_pos (h : value s.u s.v (p.atIndex k) = 0)
    (hl : (⟨p, true⟩ : Literal) ∈ c) : Holds s k c :=
  ⟨_, hl, by simpa [Literal.TrueAt] using h⟩

private theorem holds_pair
    (h : value s.u s.v (p.atIndex k) = 0 → value s.u s.v (q.atIndex k) ≠ 0) :
    Holds s k [⟨p, false⟩, ⟨q, false⟩] := by
  by_cases hz : value s.u s.v (p.atIndex k) = 0
  · exact ⟨⟨q, false⟩, by simp, by simpa [Literal.TrueAt] using h hz⟩
  · exact ⟨⟨p, false⟩, by simp, by simpa [Literal.TrueAt] using hz⟩

private theorem at_sub (h : d ≤ p.b) (k : Nat) :
    (p.sub d).atIndex k = p.atIndex k - d := by
  unfold Point.atIndex Point.sub
  simp only
  omega

private theorem at_rem (ha : d ∣ p.a) (k : Nat) :
    p.atIndex k % d = p.b % d := by
  unfold Point.atIndex
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd ha k),
    Nat.zero_add, Nat.mod_mod]

private theorem at_div (ha : d ∣ p.a) (hd : 0 < d) (k : Nat) :
    (p.div d).atIndex k = p.atIndex k / d := by
  change p.a/d * k + p.b/d = (p.a*k + p.b)/d
  obtain ⟨a, ha⟩ := ha
  rw [ha, Nat.mul_div_cancel_left _ hd, Nat.mul_assoc, Nat.mul_add_div hd]

private theorem at_dvd (ha : d ∣ p.a) (hb : d ∣ p.b) (k : Nat) :
    d ∣ p.atIndex k := Nat.dvd_add (Nat.dvd_mul_right_of_dvd ha k) hb

private theorem at_recover (ha : d ∣ p.a) (hq : d ∣ p.atIndex k) (hd : 0 < d) :
    d ∣ p.b ∧ (p.div d).atIndex k = p.atIndex k / d :=
  ⟨(Nat.dvd_add_right (Nat.dvd_mul_right_of_dvd ha k)).mp hq, at_div ha hd k⟩

private theorem div_clause (ha : d ∣ p.a) (hb : d ∣ p.b) (hd : d = 2 ∨ d = 3)
    (hp : 0 < p.b) :
    Holds s k [⟨p, false⟩, ⟨p.div d, false⟩] := by
  apply holds_pair
  intro hz
  have ht := at_dvd ha hb k
  have hn : 0 < p.atIndex k := by unfold Point.atIndex; omega
  have he := Nat.mul_div_cancel' ht
  rw [at_div ha (by omega)]
  have hq : 0 < p.atIndex k / d := by rcases hd with rfl|rfl <;> omega
  exact quotient_ne hd hq (by rwa [he])

def alternatives (s : Spec) (p : Point) : Clause :=
  [⟨p, true⟩, ⟨p.sub s.u, true⟩, ⟨p.sub s.v, true⟩] ++
    (if 2 ∣ p.b then [⟨p.div 2, true⟩] else []) ++
    (if 3 ∣ p.b then [⟨p.div 3, true⟩] else [])

private theorem alternatives_sound (hu : 0 < s.u) (hv : s.u < s.v)
    (ha : 30 ∣ p.a) (hb : s.v < p.b) : Holds s k (alternatives s p) := by
  have hm : s.v ≤ p.atIndex k := by unfold Point.atIndex; omega
  by_cases h : value s.u s.v (p.atIndex k) = 0
  · exact holds_pos h (by simp [alternatives])
  by_cases h₁ : value s.u s.v (p.atIndex k - s.u) = 0
  · apply holds_pos (p := p.sub s.u)
    · rwa [at_sub (by omega)]
    · simp [alternatives]
  by_cases h₂ : value s.u s.v (p.atIndex k - s.v) = 0
  · apply holds_pos (p := p.sub s.v)
    · rwa [at_sub (by omega)]
    · simp [alternatives]
  rcases gate_cases (gate_of_ne hu hv hm h h₂ h₁) with ⟨hd, hz⟩ | ⟨hd, hz⟩
  · obtain ⟨hd', he⟩ := at_recover (by omega : 2 ∣ p.a) hd (by decide)
    rw [← he] at hz
    exact holds_pos hz (by simp [alternatives, hd'])
  · obtain ⟨hd', he⟩ := at_recover (by omega : 3 ∣ p.a) hd (by decide)
    rw [← he] at hz
    exact holds_pos hz (by simp [alternatives, hd'])

/-- Primary clauses. The constant part is strictly larger than the
larger subtraction, and the slope is divisible by 2, 3 and 5. -/
def primary (s : Spec) (p : Point) (tag : Nat) : Option Clause :=
  if 30 ∣ p.a ∧ s.v < p.b then
    match tag with
    | 1 => if s.lo ≤ p.a ∧ p.a ≤ s.hi ∧ p.b ≤ s.extra ∧ p.b%5 = s.residue ∧
        p.a ∈ s.slopes ∧ p.a ≤ 2*p.b ∧ 2*p.b < 3*p.a then
        some [⟨p, false⟩] else none
    | 2 => some [⟨p, false⟩, ⟨p.sub s.u, false⟩]
    | 3 => some [⟨p, false⟩, ⟨p.sub s.v, false⟩]
    | 4 => if 2 ∣ p.b then some [⟨p, false⟩, ⟨p.div 2, false⟩] else none
    | 5 => if 3 ∣ p.b then some [⟨p, false⟩, ⟨p.div 3, false⟩] else none
    | 6 => some (alternatives s p)
    | _ => none
  else none

private theorem primary_sound (hu : 0 < s.u) (hv : s.u < s.v) (hn : ¬Hit s k)
    {tag : Nat} (h : primary s p tag = some c) : Holds s k c := by
  unfold primary at h
  split at h
  · rename_i guard
    obtain ⟨ha, hb⟩ := guard
    have hm : s.v ≤ p.atIndex k := by unfold Point.atIndex; omega
    split at h
    · split at h
      · rename_i h'
        obtain ⟨hl, hr, hs, he, ha', hbl, hbr⟩ := h'
        cases h
        refine ⟨⟨p, false⟩, by simp, ?_⟩
        simp only [Literal.TrueAt, Bool.false_eq_true, ite_false]
        intro hz
        apply hn
        refine ⟨p.atIndex k, ?_, ?_, ?_, hz, ?_⟩
        · have := Nat.mul_le_mul_right k hl
          unfold Point.atIndex
          omega
        · have := Nat.mul_le_mul_right k hr
          unfold Point.atIndex
          omega
        · exact (at_rem (p := p) (d := 5) (by omega) k).trans he
        · apply List.mem_map.mpr
          refine ⟨p.a, ha', ?_⟩
          have eq : (2 * p.atIndex k + p.a) / (2*p.a) = k+1 := by
            apply Nat.div_eq_of_lt_le
            · unfold Point.atIndex
              rw [Nat.mul_comm (k+1), Nat.mul_succ, Nat.mul_assoc]
              omega
            · unfold Point.atIndex
              rw [Nat.mul_comm (k+1+1), Nat.mul_succ, Nat.mul_succ, Nat.mul_assoc]
              omega
          change (2 * p.atIndex k + p.a) / (2*p.a) - 1 = k
          rw [eq]
          omega
      · contradiction
    · cases h
      apply holds_pair
      rw [at_sub (by omega)]
      exact sub_u_ne hu (by omega)
    · cases h
      apply holds_pair
      rw [at_sub (by omega)]
      exact sub_v_ne (by omega) hm
    · split at h
      · rename_i hd
        cases h
        exact div_clause (by omega) hd (Or.inl rfl) (by omega)
      · contradiction
    · split at h
      · rename_i hd
        cases h
        exact div_clause (by omega) hd (Or.inr rfl) (by omega)
      · contradiction
    · cases h
      exact alternatives_sound hu hv ha hb
    · contradiction
  · contradiction

/-! ## Replay of reverse unit propagation

The data use one natural number per literal or hint. A point is packed
as `a*10^7+b`. A literal uses twice the packed point plus a sign bit
(zero for positive). A primary hint uses eight times the packed point
plus the tag above. A multiple of eight refers to an earlier learned
clause, counting back from the most recent one.
-/

private def input (s : Spec) : UnitProof.Input :=
  fun r => primary s (point (r/8)) (r%8)

def lookup (s : Spec) (db : List Clause) (r : Nat) : Option Clause :=
  UnitProof.lookup (input s) db r

def Valid (s : Spec) (k : Nat) (db : List Clause) : Prop :=
  ∀ c ∈ db, Holds s k c

def propagate (s : Spec) (db : List Clause) : List Nat → Clause → Bool :=
  UnitProof.propagate (input s) db

def checkFrom (s : Spec) : List Step → List Clause → Bool :=
  UnitProof.checkFrom (input s)

def check (s : Spec) (steps : List Step) : Bool := checkFrom s steps []

theorem sound (hu : 0 < s.u) (hv : s.u < s.v) {steps : List Step}
    (h : check s steps = true) (k : Nat) : Hit s k := by
  apply Classical.byContradiction
  intro hn
  exact UnitProof.sound (base := input s) (truth := Literal.TrueAt s k)
    (fun _ _ h' => primary_sound hu hv hn h') (fun _ h' => flip_ne h') h

/-! ## Consequences of an affine cover -/

def hitsBelow (s : Spec) (n : Nat) : List Nat :=
  (List.range n).filter fun m => m%5 == s.residue && decide (value s.u s.v m = 0)

private theorem index_length (s : Spec) (l : List Nat) :
    (l.flatMap (indices s)).length = l.length * s.slopes.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]
    simp [indices]

/-- Each of the first `n` parameters contributes a witness, and each
zero heap accounts for at most one parameter per slope. -/
theorem density (h : ∀ k, Hit s k) (n : Nat) :
    n ≤ (hitsBelow s (s.hi * n + s.extra + 1)).length * s.slopes.length := by
  rw [← index_length]
  have hs : List.range n ⊆ (hitsBelow s (s.hi * n + s.extra + 1)).flatMap (indices s) := by
    intro k hk
    have ht := List.mem_range.mp hk
    obtain ⟨m, _, hm, hr, hz, hi⟩ := h k
    have := Nat.mul_le_mul_left s.hi (Nat.le_of_lt ht)
    apply List.mem_flatMap.mpr
    refine ⟨m, ?_, hi⟩
    simp [hitsBelow, hr, hz, show m < s.hi * n + s.extra + 1 by omega]
  simpa only [List.length_range] using List.Nodup.length_le_of_subset (List.nodup_range) hs

theorem arbitrarily_large (h : ∀ k, Hit s k) (hl : 0 < s.lo) (n : Nat) :
    ∃ m, n ≤ m ∧ m%5 = s.residue ∧ value s.u s.v m = 0 := by
  obtain ⟨m, hm, _, hr, hz, _⟩ := h n
  exact ⟨m, Nat.le_trans (by simpa using Nat.mul_le_mul_right n hl) hm, hr, hz⟩

def count (u v r n : Nat) : Nat :=
  ((List.range n).filter fun m => m%5 == r && decide (value u v m = 0)).length

/-- A finite inequality for every cutoff, hence positive lower density
whenever the certified upper slope is positive. -/
theorem count_bound (h : ∀ k, Hit s k) (hp : 0 < s.hi) (N : Nat) :
    N ≤ (s.hi * s.slopes.length) * count s.u s.v s.residue N + s.extra := by
  by_cases hn : N ≤ s.extra
  · omega
  let t := N - s.extra - 1
  let n := t / s.hi + 1
  have hm := Nat.mod_add_div t s.hi
  have hr := Nat.mod_lt t hp
  have hs : List.range n ⊆ (hitsBelow s N).flatMap (indices s) := by
    intro k hk
    have ht := List.mem_range.mp hk
    obtain ⟨m, _, hml, hr', hz, hi⟩ := h k
    have := Nat.mul_le_mul_left s.hi (show k ≤ t / s.hi by unfold n at ht; omega)
    apply List.mem_flatMap.mpr
    refine ⟨m, ?_, hi⟩
    simp [hitsBelow, hr', hz, show m < N by unfold t at *; omega]
  have hc := List.Nodup.length_le_of_subset List.nodup_range hs
  rw [List.length_range, index_length, Nat.mul_comm] at hc
  have h₀ : N ≤ s.hi * n + s.extra := by
    unfold n
    rw [Nat.mul_succ]
    unfold t at *
    omega
  rw [Nat.mul_assoc]
  exact Nat.le_trans h₀ (Nat.add_le_add_right (Nat.mul_le_mul_left s.hi hc) _)

/-- A zero of the specified residue occurs at or after every start
and before the displayed affine upper bound. -/
theorem window (h : ∀ k, Hit s k) (hp : 0 < s.lo) (d : Nat) (he : s.hi = d * s.lo)
    (N : Nat) :
    ∃ m, N ≤ m ∧ m ≤ d * N + (s.hi + s.extra) ∧ m%5 = s.residue ∧ value s.u s.v m = 0 := by
  obtain ⟨m, hl, hr, hres, hz, _⟩ := h (N / s.lo + 1)
  have hm := Nat.mod_add_div N s.lo
  have hlt := Nat.mod_lt N hp
  have hd := Nat.mul_le_mul_left d (show s.lo * (N / s.lo) ≤ N by omega)
  rw [← Nat.mul_assoc, ← he] at hd
  rw [Nat.mul_succ] at hl hr
  exact ⟨m, by omega, by omega, hres, hz⟩

end IMark.Long.ResidueHits
