import IMark.Research.Tracks

/-!
# All four subtraction pairs of sum nine fail to converge

The division rules are exact division by 2 and 3. A three-way residue
table suffices: it marks forced zeros by 2, excluded zeros by 0, and
leaves other positions (1) unresolved. Shifting by 108 preserves the
residues modulo 18 of a heap, its half and its third.
-/

namespace IMark.Long.Nine

open Tracks

variable {u v m n c k : Nat}

/-- Entries depend on the residue modulo nine and possibly parity. -/
def label (u m : Nat) : Nat :=
  let r := m % 9
  if r = 0 ∨ (u = 3 ∧ m%3 = 0) then 1
  else if (u = 1 ∧ (r = 2 ∨ r = 7 ∨ (r = 5 ∧ m%2 = 1))) ∨
          (u = 2 ∧ (r = 4 ∨ r = 5 ∨ (r = 8 ∧ m%2 = 1))) ∨
          (u = 3 ∧ (r = 4 ∨ r = 5)) ∨
          (u = 4 ∧ (r = 1 ∨ r = 8 ∨ (r = 7 ∧ m%2 = 1))) then 2
  else 0

private theorem label_eq (u : Nat) (h : m%18 = n%18) : label u m = label u n := by
  unfold label
  rw [show m%9 = n%9 by omega, show m%2 = n%2 by omega, show m%3 = n%3 by omega]

/-- This is the local consistency test at a representative heap. -/
private abbrev Compatible (u m : Nat) : Prop :=
  (label u m = 2 → label u (m-(9-u)) = 0 ∧ label u (m-u) = 0 ∧
    (2 ∣ m → label u (m/2) = 0) ∧ (3 ∣ m → label u (m/3) = 0)) ∧
  (label u m = 0 → label u (m-(9-u)) = 2 ∨ label u (m-u) = 2 ∨
    (2 ∣ m ∧ label u (m/2) = 2) ∨ (3 ∣ m ∧ label u (m/3) = 2))

private theorem representatives :
    ∀ u : Fin 5, 0 < u.val → ∀ i : Fin 108, Compatible u.val (108+i.val) := by
  decide +kernel

private theorem compatible (hu : 0 < u) (hv : u < 9-u) (hm : 15 ≤ m) :
    Compatible u m := by
  let n := 108 + m%108
  have h : Compatible u n :=
    representatives ⟨u, by omega⟩ hu ⟨m%108, by omega⟩
  have he : m%108 = n%108 := by unfold n; omega
  have hn : 15 ≤ n := by unfold n; omega
  unfold Compatible
  rw [label_eq u (m := m) (n := n) (by omega),
    label_eq u (m := m-(9-u)) (n := n-(9-u)) (by omega),
    label_eq u (m := m-u) (n := n-u) (by omega),
    label_eq u (m := m/2) (n := n/2) (by omega),
    label_eq u (m := m/3) (n := n/3) (by omega),
    show 2 ∣ m ↔ 2 ∣ n by omega, show 3 ∣ m ↔ 3 ∣ n by omega]
  exact h

private abbrev Correct (u m : Nat) : Prop :=
  (label u m = 2 → value u (9-u) m = 0) ∧
  (label u m = 0 → value u (9-u) m ≠ 0)

private theorem initial : ∀ u : Fin 5, 0 < u.val → ∀ m : Fin 15,
    5 ≤ m.val → Correct u.val m.val := by
  decide +kernel

/-- Induction transfers the finite table to every heap from five on. -/
theorem correct (hu : 0 < u) (hv : u < 9-u) (hm : 5 ≤ m) :
    (label u m = 2 → value u (9-u) m = 0) ∧
    (label u m = 0 → value u (9-u) m ≠ 0) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hs : m < 15
    · exact initial ⟨u, by omega⟩ hu ⟨m, hs⟩ hm
    have hv' := ih (m-(9-u)) (by omega) (by omega)
    have hu' := ih (m-u) (by omega) (by omega)
    have h₂ := ih (m/2) (by omega) (by omega)
    have h₃ := ih (m/3) (by omega) (by omega)
    have hc := compatible hu hv (m := m) (by omega)
    constructor
    · intro h
      obtain ⟨h₁, h₀, hd, hd'⟩ := hc.1 h
      refine (real_zero_iff hu hv (by omega)).mpr ⟨hv'.2 h₁, hu'.2 h₀, ?_⟩
      intro g
      rcases gate_cases g with ⟨he, hz⟩ | ⟨he, hz⟩
      · exact h₂.2 (hd he) hz
      · exact h₃.2 (hd' he) hz
    intro h hz
    rcases hc.2 h with h₁ | h₀ | ⟨hd, hh⟩ | ⟨hd, hh⟩
    · exact sub_v_ne (by omega) (by omega) hz (hv'.1 h₁)
    · exact sub_u_ne hu (by omega) hz (hu'.1 h₀)
    · apply quotient_ne (d := 2) (Or.inl rfl) (by omega) _ (h₂.1 hh)
      rwa [show 2*(m/2) = m by omega]
    · apply quotient_ne (d := 3) (Or.inr rfl) (by omega) _ (h₃.1 hh)
      rwa [show 3*(m/3) = m by omega]

/-- A residue supporting a false zero track for each subtraction pair.
In order of increasing smaller subtraction these are 8, 2, 2, and 4. -/
def phase (u : Nat) : Nat := if u = 1 then 8 else if u = 4 then 4 else 2

theorem track (hu : 0 < u) (hv : u < 9-u) (hm : 18 ≤ m)
    (hr : m%9 = phase u) :
    value u (9-u) m ≠ 0 ∧ 0 ∉ divValues u (9-u) m := by
  have hc : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
  have h₀ : label u m = 0 := by
    rcases hc with rfl | rfl | rfl | rfl <;> simp [phase] at hr <;>
      simp [label, hr] <;> omega
  refine ⟨(correct hu hv (by omega)).2 h₀, ?_⟩
  intro g
  rcases gate_cases g with ⟨hd, hz⟩ | ⟨hd, _⟩
  · apply (correct hu hv (m := m/2) (by omega)).2 _ hz
    rcases hc with rfl | rfl | rfl | rfl <;> simp [phase] at hr <;>
      unfold label <;> simp only <;> split <;> try split
    all_goals omega
  · unfold phase at hr
    split at hr <;> try split at hr
    all_goals omega

/-- For every depth the legal all-zero seed can remain wrong at that
distance along the selected progression. -/
theorem no_bound (hu : 0 < u) (hv : u < v) (hp : u+v = 9) (c : Nat) :
    ¬ PaperBound u v c := by
  have he : v = 9-u := by omega
  subst v
  intro hc
  let n := 18 + phase u
  have hs (j : Nat) : 18 ≤ n+j*(u+(9-u)) ∧ (n+j*(u+(9-u)))%9 = phase u := by
    rw [hp]
    unfold n phase
    split <;> try split
    all_goals omega
  have ht (j : Nat) := track hu hv (hs j).1 (hs j).2
  have h := track_bound hu hv hc (k := c) (n := n) (by unfold n; omega)
    (fun j _ _ => (ht j).2) (ht c).1
  rw [hp] at h
  omega

end IMark.Long.Nine
