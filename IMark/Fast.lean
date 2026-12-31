import IMark.Game

/-!
# Evaluating a large heap using a convergence bound

Only the division followers in the last c positions are needed.
A memo table shares these queries across the recursive computation.
The proof applies to *any* correct convergence bound, with no hypothesis
on the contents of an external oracle.
-/

namespace IMark.Fast

abbrev Cache := Std.HashMap Nat Nat

variable {s a c n q m : Nat} {D : List Nat} {C : Cache}

/-- Division queries from the window (a, a+c]. -/
def queries (D : List Nat) (a c : Nat) : List Nat :=
  (List.range c).flatMap (fun i => divisions D (a + i + 1))

theorem mem_queries : q ∈ queries D a c ↔
    ∃ m, a < m ∧ m ≤ a + c ∧ q ∈ divisions D m := by
  simp only [queries, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, hq⟩
    exact ⟨_, by omega, by omega, hq⟩
  · rintro ⟨m, hlo, hhi, hq⟩
    exact ⟨m - a - 1, by omega, by rwa [show a + (m - a - 1) + 1 = m by omega]⟩

/-- Read only the subtraction chain leading to the given endpoint.
The entire initial block is guessed to be zero. -/
def recover (s : Nat) (D : List Nat) (a : Nat) (C : Cache) (m : Nat) : Nat :=
  if 0 < s ∧ a + s ≤ m then
    mex (recover s D a C (m - s) :: (divisions D m).map (fun q => C.getD q 0))
  else 0
termination_by m

def Correct (s : Nat) (D : List Nat) (C : Cache) : Prop :=
  ∀ i, i ∈ C → C.getD i 0 = grundy s D i

private theorem recover_guess (hC : Correct s D C)
    (hmem : ∀ i ∈ queries D a c, i ∈ C) (hm : m ≤ a + c) :
    recover s D a C m = guess s D a (fun _ => 0) m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [recover, guess]
    split
    · have hv : (divisions D m).map (fun q => C.getD q 0) = divValues s D m :=
        List.map_congr_left (fun q hq =>
          hC q (hmem q (mem_queries.mpr ⟨m, by omega, hm, hq⟩)))
      rw [hv, ih (m - s) (by omega) (by omega)]
    · rfl

theorem recover_correct (hs : 0 < s) (hc : ConvergesIn s D c) (hn : c ≤ n)
    (hC : Correct s D C) (hmem : ∀ i ∈ queries D (n - c) c, i ∈ C) :
    recover s D (n - c) C n = grundy s D n := by
  rw [recover_guess hC hmem (by omega)]
  exact hc.2 _ _ (guess_follows hs D _ _) _ (by omega)

/-- Each request preserves every earlier key, adds its own and leaves
the cache correct. -/
private def Serves (s : Nat) (D : List Nat) (visit : Nat → Cache → Cache) : Prop :=
  ∀ n C, Correct s D C → Correct s D (visit n C) ∧
    (∀ i ∈ C, i ∈ visit n C) ∧ n ∈ visit n C

private theorem batch {visit : Nat → Cache → Cache} (hv : Serves s D visit)
    (xs : List Nat) (hC : Correct s D C) :
    let B := xs.foldl (fun acc i => visit i acc) C
    Correct s D B ∧ (∀ i ∈ C, i ∈ B) ∧ ∀ i ∈ xs, i ∈ B := by
  induction xs generalizing C with
  | nil => exact ⟨hC, fun _ h => h, by simp⟩
  | cons x xs ih =>
    obtain ⟨h', keep, hx⟩ := hv x C hC
    obtain ⟨hb, keep', mem⟩ := ih h'
    refine ⟨hb, fun i hi => keep' _ (keep i hi), ?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | ht
    · exact keep' _ hx
    · exact mem i ht

private theorem insert_correct (hC : Correct s D C) (n : Nat) :
    Correct s D (C.insert n (grundy s D n)) ∧
    (∀ i ∈ C, i ∈ C.insert n (grundy s D n)) ∧ n ∈ C.insert n (grundy s D n) := by
  refine ⟨?_, fun _ hi => Std.HashMap.mem_insert.mpr (Or.inr hi), by simp⟩
  intro i hi
  rw [Std.HashMap.getD_insert]
  split
  · rename_i he
    rw [beq_iff_eq.mp he]
  · rename_i hn
    exact hC i ((Std.HashMap.mem_insert.mp hi).resolve_left hn)

/-- Fuel bounds recursion depth. The fallback at zero is the definition
by ordinary play, so safety does not depend on a complexity estimate. -/
def fill (s : Nat) (D : List Nat) (c : Nat) : Nat → Nat → Cache → Cache
  | 0, n, C => C.insert n (grundy s D n)
  | fuel + 1, n, C =>
    if n ∈ C then C
    else if n ≤ c then C.insert n (grundy s D n)
    else
      let xs := queries D (n - c) c
      let B := xs.foldl (fun acc i => fill s D c fuel i acc) C
      B.insert n (recover s D (n - c) B n)

private theorem fill_correct (hs : 0 < s) (hc : ConvergesIn s D c) (fuel : Nat) :
    Serves s D (fill s D c fuel) := by
  induction fuel with
  | zero =>
    intro n C hC
    exact insert_correct hC n
  | succ fuel ih =>
    intro n C hC
    rw [fill]
    split
    · exact ⟨hC, fun _ h => h, by assumption⟩
    split
    · exact insert_correct hC n
    obtain ⟨hb, keep, mem⟩ := batch ih (queries D (n - c) c) hC
    dsimp only
    rw [recover_correct hs hc (by omega) hb mem]
    obtain ⟨h', keep', hn⟩ := insert_correct hb n
    exact ⟨h', fun i hi => keep' i (keep i hi), hn⟩

/-- The cache is exposed so a demo can report how many heaps were evaluated. -/
def cache (s : Nat) (D : List Nat) (c n : Nat) : Cache :=
  fill s D c (n.log2 + 1) n ∅

def eval (s : Nat) (D : List Nat) (c n : Nat) : Nat :=
  (cache s D c n).getD n 0

theorem eval_correct (hs : 0 < s) (hc : ConvergesIn s D c) (n : Nat) :
    eval s D c n = grundy s D n := by
  have hempty : Correct s D ∅ := by intro _ h; simp at h
  obtain ⟨h, _, hn⟩ := fill_correct hs hc (n.log2 + 1) n ∅ hempty
  exact h n hn

end IMark.Fast
