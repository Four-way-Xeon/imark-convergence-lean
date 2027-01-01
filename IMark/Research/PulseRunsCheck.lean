import IMark.Research.LaneCheck
import IMark.Research.Sparse

/-!
# Checking constant runs on the heaps 6*n+5

A test forbids a given run in one residue class of starting indices,
or requires that such a run extend by one further loss. Small quotients
are checked against the actual opening. For all larger quotients the
heaps are affine functions of one unrestricted natural number k.
-/

namespace IMark.Long.Pulse.Sixth

def Loss (u n : Nat) := value u (5-u) (6*n+5) = 0

def Run (u n len : Nat) (loss : Bool) :=
  ∀ i, i < len → (Loss u (n+i) ↔ loss = true)

namespace Check

open ResidueHits

structure Test where
  u : Nat
  d : Nat
  r : Nat
  len : Nat
  loss : Bool
  extra : Bool

def Test.base (s : Test) := if s.d ≤ 6 then 4 else 1

def Valid (s : Test) := (s.u = 1 ∨ s.u = 2) ∧ 0 < s.d ∧ s.r < s.d ∧
  s.d*(s.base-1)+s.r+s.len < 384

instance (s : Test) : Decidable (Valid s) := by unfold Valid; infer_instance

def Counter (s : Test) (n : Nat) :=
  Run s.u n s.len s.loss ∧ (s.extra = true → ¬ Loss s.u (n+s.len))

def Reject (s : Test) := ∀ n, n%s.d = s.r → ¬ Counter s n

private def opening (u : Nat) :=
  if u = 1 then 0x4a1094290a5290a429094292942529290a5285290a4a10a429285290a4a10a429285294a5294a5290a5294a4a14a5294a5294a5294a529285294a5294a509429294294a4a52928529425294a509429294294a4294a129294250a4a1094a5294a50a4294a14a529285294a4a5294a5294a5294a5294a5294a5290a5290a5294a4290a5290a5294a4a5094290a528529294a1290a5285290a4a14290a4290a5294a4a50942929425294a5294a5294a5294a5094a5294a5294a509429294a4a14a5294290a52850a5294a5294a10a429285290a4a14294a142828285294a4a5292850a4290a5294a5294a5294a5294a5294a528524a509294a4a5094292942850a42529290a5284a4294a1429094a5294250a4a149429285290a490a5294a4a10a5
  else 0x318c63188c318862308c61186218862308c6118c231862308c6118c231862308c61186231862308c6118c218863188c61186206318c6230862188c318c62188621886318c623086318c6318c62188c6230c62318c318c6230c62318863186230c623188c61186218c4630863118623188c318c61186218c46188c61186218c4618c23118c218862318c6318c231862308c6118620c62318c318c6230c62188c318c6230c62318831886230863188c318c6230c62318c318621886318c6230862188c631846308c6318c631846318c6118622318c318c6230c6318621886318c6318c6230c6188c6318c62188c6230c631862188631886318c6218862188c62318863118620c61886231886230c631862308c6118c31886230c606318c6230863

private def bit (s : Test) (k i : Nat) :=
  (opening s.u).testBit (6*(s.d*k+s.r+i)+5)

def Early (s : Test) :=
  ∀ k ∈ List.range s.base,
    ¬ ((∀ i ∈ List.range s.len, bit s k i = true ↔ s.loss = true) ∧
      (s.extra = true → ¬ bit s k s.len = true))

instance (s : Test) : Decidable (Early s) := by unfold Early; infer_instance

private def game (s : Test) : LaneGrid.Check.Spec := ⟨s.u,5-s.u,0,0,0⟩

private def heap (s : Test) (i : Nat) : Point :=
  ⟨6*s.d,6*(s.d*s.base+s.r+i)+5⟩

private def sample (s : Test) (i : Nat) : Option Clause :=
  if i < s.len then some [⟨heap s i,s.loss⟩]
  else if i = s.len ∧ s.extra = true then some [⟨heap s i,false⟩]
  else none

def input (s : Test) (r : Nat) : Option Clause :=
  if r%8 = 1 then sample s (r/8)
  else LaneGrid.Check.standard (game s) (point (r/8)) (r%8)

variable {s : Test} {n k i r : Nat} {c : Clause}

private theorem early_cases (g : Valid s) (start : Early s) (hk : k < s.base)
    (bad : Counter s (s.d*k+s.r)) : False := by
  obtain ⟨gu,_,_,small⟩ := g
  have known : Sparse.Known s.u (5-s.u) ⟨0,2304,opening s.u⟩ :=
    Sparse.base_sound (by omega) (by omega) (by
      rcases gu with h|h <;> rw [h] <;> decide +kernel)
  have read (j : Nat) (hj : j ≤ s.len) : bit s k j = true ↔ Loss s.u (s.d*k+s.r+j) := by
    have le := Nat.mul_le_mul_left s.d (show k ≤ s.base-1 by omega)
    have z := known (6*(s.d*k+s.r+j)+5) (by change _ < 2304; omega)
    simpa only [bit,Loss,Nat.zero_add] using z
  apply start k (List.mem_range.mpr hk)
  constructor
  · intro j hj
    have lo := List.mem_range.mp hj
    exact (read j (by omega)).trans (bad.1 j lo)
  intro e b
  exact bad.2 e ((read _ (Nat.le_refl _)).mp b)

private theorem samples (bad : Counter s (s.d*(k+s.base)+s.r))
    (he : sample s i = some c) :
    UnitProof.Holds (LaneGrid.Check.truth (game s) k) c := by
  have eq : (heap s i).atIndex k = 6*(s.d*(k+s.base)+s.r+i)+5 := by
    change 6*s.d*k+(6*(s.d*s.base+s.r+i)+5) = _
    rw [Nat.mul_add s.d k, Nat.mul_assoc 6 s.d]
    omega
  unfold sample at he
  split at he
  · rename_i ok
    cases he
    refine ⟨_,List.mem_singleton_self _,?_⟩
    unfold LaneGrid.Check.truth game
    simp only [eq]
    have z := bad.1 i ok
    split
    · exact z.mpr (by assumption)
    exact fun v => by apply ‹¬ s.loss = true›; exact z.mp v
  split at he <;> try contradiction
  rename_i ok
  cases he
  refine ⟨_,List.mem_singleton_self _,?_⟩
  change value s.u (5-s.u) ((heap s i).atIndex k) ≠ 0
  rw [eq,ok.1]
  exact bad.2 ok.2

private theorem initial (g : Valid s) (bad : Counter s (s.d*(k+s.base)+s.r))
    (he : input s r = some c) :
    UnitProof.Holds (LaneGrid.Check.truth (game s) k) c := by
  unfold input at he
  split at he
  · exact samples bad he
  exact LaneGrid.Check.standard_sound (s := game s)
    (by change Rank.Star s.u (5-s.u); have := g.1; unfold Rank.Star; omega) he

theorem sound {data : List Step} (g : Valid s) (start : Early s)
    (ok : UnitProof.check (input s) data = true) : Reject s := by
  intro t h bad
  let q := t/s.d
  have eq : t = s.d*q+s.r := by
    have := Nat.mod_add_div t s.d
    unfold q
    omega
  rw [eq] at bad
  by_cases small : q < s.base
  · exact early_cases g start small bad
  obtain ⟨j,hj⟩ : ∃ j, q = j+s.base := ⟨q-s.base,by omega⟩
  rw [hj] at bad
  exact UnitProof.sound (fun _ _ he => initial g bad he) (by
    intro l
    unfold LaneGrid.Check.truth Literal.flip
    cases e : l.positive <;> simp) ok

end Check
end IMark.Long.Pulse.Sixth
