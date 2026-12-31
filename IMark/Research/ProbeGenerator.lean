import IMark.Research.ProbeDecoder

/-!
# A finite algorithm for generating a valid probe table

The generated table is a plain Lean definition. It enumerates synthetic
targets and tests all candidate schedules of the stated finite size.
No decision about occurrence in the infinite game word is made.
The bounds are very large. The algorithm establishes computability,
without claiming that exhaustive enumeration is practical.

The remaining condition quantifies over every starting heap and a common
delay. This generator is not a decision procedure for uniform convergence.
-/

namespace IMark.Driven

namespace ProbeCover

variable {q B N H : Nat} {targets : Nat → Nat → Nat}

/-- A candidate, written as an integer, hits every target in the family. -/
def passes (q B N : Nat) (targets : Nat → Nat → Nat) (y : Nat) : Bool :=
  (List.range B).all fun x =>
    (List.range N).any fun i => letter q y i == targets x i

/-- Select the first covering word. The fallback is unreachable under
the proved size condition. -/
def search (q B N : Nat) (targets : Nat → Nat → Nat) : Nat :=
  ((List.range (q^N)).find? (passes q B N targets)).getD 0

private theorem passes_iff (y : Nat) :
    passes q B N targets y = true ↔ ∀ x < B, ∃ i < N, letter q y i = targets x i := by
  simp [passes,List.all_eq_true,List.any_eq_true]

theorem search_ok (hq : 0 < q) (bound : B*(q-1)^N < q^N)
    (valid : ∀ x i, targets x i < q) :
    ∀ x < B, ∃ i < N, letter q (search q B N targets) i = targets x i := by
  obtain ⟨s,ok,hits⟩ := exists_test hq bound targets valid
  have good : passes q B N targets (block q s N) = true := by
    apply (passes_iff _).mpr
    intro x hx
    obtain ⟨i,hi,e⟩ := hits _ hx
    exact ⟨i,hi,(letter_block ok _ hi).trans e⟩
  apply (passes_iff _).mp
  unfold search
  cases he : (List.range (q^N)).find? (passes q B N targets) with
  | none => exact False.elim ((List.find?_eq_none.mp he) _ (List.mem_range.mpr (block_lt ok N)) good)
  | some y => exact List.find?_some he

def schedule (q B H N : Nat) (targets : Nat → Nat → Nat) (i : Nat) : Nat :=
  let groups := fun x j => block q (fun r => targets x (j*H+r)) H
  let s := search (q^H) B N groups
  letter q (letter (q^H) s ((i/H)%N)) (i%H)

theorem schedule_ok (hq : 0 < q) (hH : 0 < H) (bound : B*(q^H-1)^N < (q^H)^N)
    (valid : ∀ x i, targets x i < q) :
    let table := schedule q B H N targets
    (∀ i, table i < q) ∧ Periodic table (H*N) ∧
      ∀ x < B, ∃ b, b+H ≤ H*N ∧ ∀ i < H, table (b+i) = targets x (b+i) := by
  let groups := fun x j => block q (fun r => targets x (j*H+r)) H
  have ok : ∀ x i, groups x i < q^H := fun x i =>
    block_lt (f := fun r => targets x (i*H+r)) (fun _ => valid _ _) _
  have hit := search_ok (Nat.pow_pos hq) bound ok
  refine ⟨fun _ => letter_lt hq _ _,?_,?_⟩
  · intro i
    unfold schedule
    rw [Nat.add_mul_div_left _ _ hH,Nat.add_mod_right,Nat.add_mul_mod_self_left]
  intro x hx
  obtain ⟨j,hj,e⟩ := hit x hx
  refine ⟨j*H,?_,?_⟩
  · rw [← Nat.succ_mul,Nat.mul_comm H]
    exact Nat.mul_le_mul_right _ hj
  intro i hi
  change letter q (letter (q^H) (search (q^H) B N groups) (((j*H+i)/H)%N))
    ((j*H+i)%H) = _
  rw [Nat.add_comm (j*H),Nat.add_mul_div_right _ _ hH,Nat.div_eq_of_lt hi,
    Nat.zero_add,Nat.mod_eq_of_lt hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,e,Nat.add_comm i]
  exact letter_block (f := fun i => targets x (j*H+i)) (fun _ => valid _ _) _ hi

end ProbeCover

namespace Rules

open ProbeCover ProbeDecoder

/-- An executable finite table generator. H is the desired capture width. -/
def generateTable (R : Rules) (H : Nat) : Nat → Nat :=
  let q := R.testSize^H
  let k := depth (coefficient R) R.D.length H q
  let N := slots (coefficient R) R.D.length q k
  schedule R.testSize (capacity R k) H N (candidate R k)

theorem generateTable_ok (R : Rules) {H : Nat} (hH : R.w ≤ H) :
    R.Plan H (R.probePeriod H) (R.generateTable H) := by
  let q := R.testSize^H
  let C := coefficient R
  let k := depth C R.D.length H q
  let N := slots C R.D.length q k
  let P := H*N
  let table := schedule R.testSize (capacity R k) H N (candidate R k)
  have hq : 0 < R.testSize := Nat.mul_pos R.pairSize_pos R.radix_pos
  have hp : 0 < q := Nat.pow_pos hq
  obtain ⟨hN,space,count⟩ := enough C R.D.length H hp
  have hH' := Nat.lt_of_lt_of_le R.positive hH
  have hw : R.w ≤ 2^k := Nat.le_trans hH (Nat.le_trans (Nat.le_mul_of_pos_right H hN) space)
  obtain ⟨valid,period,hit⟩ := schedule_ok (B := capacity R k) hq hH' count (candidate_lt R k)
  have hP : 0 < P := Nat.mul_pos hH' hN
  change R.Plan H P table
  refine ⟨hH,hP,period,valid,?_⟩
  intro a f g hf hg b p hp'
  obtain ⟨z,_,start,finish⟩ := aligned hP a
  let d := P*z-a
  have eq : a+d=P*z := by unfold d;omega
  obtain ⟨x,hx,pattern⟩ := ProbeDecoder.covers hw (hf.later start) (hg.later start)
    (hp'.later (Nat.le_add_right b d))
  obtain ⟨c,hc,matchAt⟩ := hit x hx
  change c+H ≤ P at hc
  refine ⟨d+c,by omega,?_⟩
  intro j hj
  have size : P ≤ 2^k := space
  have ht := pattern (c+j) (by omega)
  have per : Periodic table P := period
  rw [show a+(d+c)+j = P*z+(c+j) by omega,show b+(d+c)+j=b+d+(c+j) by omega,
    per.repeat z (c+j)]
  exact (matchAt j hj).trans ht

theorem uniform_iff_generated (R : Rules) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.BitTest (R.generateTable R.w) T :=
  (R.generateTable_ok (Nat.le_refl _)).iff_bitTest

theorem uniform_iff_generated_true (R : Rules) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.TrueBitTest (R.generateTable R.w) T :=
  (R.generateTable_ok (Nat.le_refl _)).iff_trueBitTest

theorem uniform_iff_generated_code (R : Rules) (k : Nat) :
    let L := R.codeBits*k+1
    (∃ c, R.PaperBound c) ↔
      ∃ T, R.CodeTest (R.generateTable (R.probeWidth L)) T L (2^R.codeBits-1) := by
  let L := R.codeBits*k+1
  have h := R.generateTable_ok (by unfold probeWidth;omega : R.w ≤ R.probeWidth L)
  have hp := R.modulus_bounds.1
  have hs : 0 < R.S.length := List.length_pos_of_mem R.largest
  exact h.iff_codeTest (Nat.le_refl _) hp
    (WindowCode.lengths (m := R.codeBits) (by unfold radix at hp;omega) k)

end Rules

end IMark.Driven
