import IMark.Research.ComplexityDriverGame

/-!
# Conditional uniform-convergence decision for any finite i-Mark game

Input: the subtraction and divisor rules, and a base-b automaton outputting
the ordered list of genuine division values at every positive index.
The test is finite and executable. Its application to the actual game
requires proof of the output specification. No automaticity theorem
for the starred games is assumed or claimed.
-/

namespace IMark.Driven

open IMark.Gaps

/-- A digit automaton with list-valued output. -/
structure Source (b N : Nat) where
  first : Fin b → Fin N
  step : Fin N → Fin b → Fin N
  emit : Fin N → List Nat

variable {b N k u v c : Nat} {D : List Nat}

namespace Source

def fromTables (first : Vector (Fin N) b) (next : Vector (Vector (Fin N) b) N)
    (emit : Vector (List Nat) N) : Source b N where
  first d := first[d.val]
  step q d := next[q.val][d.val]
  emit q := emit[q.val]

variable (A : Source b N)

def graph : Machine b N := ⟨A.first, A.step, fun _ => false⟩

def Reads (hb : 1 < b) (f : Nat → List Nat) : Prop :=
  ∀ n, 0 < n → f n = A.emit (A.graph.run hb n)

variable (R : Rules)

def driver : Driver b N R.memories := ⟨A.graph, fun q => R.tick (A.emit q)⟩

theorem reads_update (hb : 1 < b) (h : A.Reads hb R.inputs) :
    (A.driver R).Reads hb R.update :=
  fun n hn => congrArg R.tick (h n hn)

/-- A worst-case polynomial number of N by M table updates, where
M = (|S| + |D| + 1)^w. Only the supplied finite tables are evaluated. -/
def check : Bool := (A.driver R).check

/-- Both outcomes are conclusive if the automaton's outputs are certified. -/
theorem decides (hb : 1 < b) (h : A.Reads hb R.inputs) :
    A.check R = true ↔ ∃ c, R.PaperBound c :=
  ((A.driver R).decides hb (A.reads_update R hb h)).trans R.uniform_iff

/-- An earlier successful level k is sufficient for a shorter bound. -/
theorem bound (hb : 1 < b) (h : A.Reads hb R.inputs)
    (hc : (A.driver R).checkAt k = true) :
    R.PaperBound (max R.w (2*b^k)) :=
  R.bound_of_reset fun n _ => (A.driver R).bound hb (A.reads_update R hb h) hc n

theorem table_bound (hb : 1 < b) (h : A.Reads hb R.inputs) (hc : A.check R = true) :
    R.PaperBound (max R.w (2*b^(cutoff N R.memories))) :=
  A.bound R hb h hc

theorem failed (hb : 1 < b) (h : A.Reads hb R.inputs) (hc : A.check R = false) :
    (¬ ∃ c, R.PaperBound c) ∧ ∃ x i p, 0 < x ∧ 0 < p ∧ p ≤ N ∧
      ∀ t, ¬ Reset R.update (b^(i+t*p)*x) (b^(i+t*p)) := by
  refine ⟨?_,(A.driver R).failure hb (A.reads_update R hb h) hc⟩
  intro he
  have := (A.decides R hb h).mpr he
  simp [hc] at this

end Source

namespace Rules

/-- The existing two-subtraction models list v before u. -/
def pair (hu : 0 < u) (hv : u < v) (D : List Nat) (hd : ∀ d ∈ D, 1 < d) : Rules where
  S := [v,u]
  D := D
  w := v
  positive := by omega
  largest := by simp
  steps_le s hs := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; omega
  divs := hd

variable (hu : 0 < u) (hv : u < v) (hd : ∀ d ∈ D, 1 < d)

theorem moves_pair (m : Nat) : (pair hu hv D hd).moves m = Residue.moves u v D m := by
  by_cases h₁ : u ≤ m <;> by_cases h₂ : v ≤ m <;>
    simp [moves, pair, Residue.moves, IMark.moves, h₁, h₂, hu, show 0 < v by omega]

theorem value_pair : (pair hu hv D hd).value = Residue.value u v D := by
  funext m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [value_eq, Residue.value_eq, moves_pair]
    apply congrArg mex
    exact List.map_congr_left fun q hq => ih q (Residue.smaller hq)

theorem inputs_pair : (pair hu hv D hd).inputs = Residue.divValues u v D := by
  funext m
  rw [inputs, value_pair]
  rfl

/-- Exact bridge, preserving the same delay and legal-window bounds. -/
theorem bound_pair (c : Nat) :
    (pair hu hv D hd).PaperBound c ↔ Residue.PaperBound u v D c := by
  have hm : (pair hu hv D hd).moves = Residue.moves u v D :=
    funext (moves_pair hu hv hd)
  unfold PaperBound Legal Follows
  rw [inputs_pair, hm]
  rfl

/-- Any two positive subtraction sizes with the two starred divisors. -/
def pair23 (hu : 0 < u) (hv : u < v) : Rules :=
  pair hu hv [2,3] (by simp)

theorem inputs_long : (pair23 hu hv).inputs = Long.divValues u v := by
  unfold pair23
  rw [inputs_pair]
  unfold Residue.divValues Long.divValues
  rw [Residue.value_23]

theorem bound_long (c : Nat) :
    (pair23 hu hv).PaperBound c ↔ Long.PaperBound u v c :=
  (bound_pair hu hv _ c).trans (Residue.paperBound_23 u v c)

end Rules

/-- Specialization to the existing model with arbitrary valid divisors. -/
theorem Source.decides_pair (A : Source b N) (hu : 0 < u) (hv : u < v)
    (hd : ∀ d ∈ D, 1 < d) (hb : 1 < b) (h : A.Reads hb (Residue.divValues u v D)) :
    A.check (Rules.pair hu hv D hd) = true ↔ ∃ c, Residue.PaperBound u v D c := by
  rw [A.decides _ hb (by rwa [Rules.inputs_pair])]
  exact exists_congr fun c => Rules.bound_pair hu hv hd c

/-- In particular this applies to (1,4) and (2,3) if the respective
input-stream hypothesis is proved independently. -/
theorem Source.decides_long (A : Source b N) (hu : 0 < u) (hv : u < v)
    (hb : 1 < b) (h : A.Reads hb (Long.divValues u v)) :
    A.check (Rules.pair23 hu hv) = true ↔ ∃ c, Long.PaperBound u v c := by
  rw [A.decides _ hb (by rwa [Rules.inputs_long])]
  exact exists_congr fun c => Rules.bound_long hu hv c

end IMark.Driven
