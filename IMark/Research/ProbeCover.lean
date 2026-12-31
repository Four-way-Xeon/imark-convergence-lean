import IMark.Research.QuotientCode

/-!
# A finite list of coordinate tests for a small family of words

A length N test word misses exactly (q−1)^N words of the same length
over q letters, where a miss means disagreement at every coordinate.
Equivalently, each target excludes (q−1)^N possible test words. If fewer
than q^N tests are excluded in total, one test hits every target.

The last lemma chooses an explicit scale for quasipolynomial families.
-/

namespace IMark.Driven.ProbeCover

variable {q x y n t B : Nat}

/-- Read the base-q digits from low to high. -/
def letter (q : Nat) (x : Nat) : Nat → Nat
  | 0 => x%q
  | i+1 => letter q (x/q) i

theorem letter_lt (hq : 0 < q) (x i : Nat) : letter q x i < q := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ hq
  | succ i ih => exact ih (x/q)

private def misses (q : Nat) (f : Nat → Nat) : Nat → List Nat
  | 0 => [0]
  | n+1 => ((List.range q).erase (f 0)).flatMap fun x =>
      (misses q (fun i => f (i+1)) n).map fun y => x+q*y

private theorem size {f : Nat → Nat} (hf : ∀ i, f i < q) (n : Nat) :
    (misses q f n).length = (q-1)^n := by
  induction n generalizing f with
  | zero => simp [misses]
  | succ n ih =>
    have remove := List.length_erase_of_mem (List.mem_range.mpr (hf 0))
    simp [misses, List.length_flatMap, List.map_const',List.sum_replicate_nat,
      ih (f := fun i => f (i+1)) (fun _ => hf _),remove,Nat.pow_succ']

private theorem avoids {f : Nat → Nat} (hq : 0 < q) (hy : y < q^n)
    (h : ∀ i < n, letter q y i ≠ f i) : y ∈ misses q f n := by
  induction n generalizing y f with
  | zero =>
    rw [Nat.pow_zero] at hy
    simp [misses,show y=0 by omega]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    have e : y%q ≠ f 0 := h 0 (by omega)
    refine ⟨y%q,(List.mem_erase_of_ne e).mpr (List.mem_range.mpr (Nat.mod_lt _ hq)),?_⟩
    apply List.mem_map.mpr
    refine ⟨y/q,ih ?_ (fun i hi => h (i+1) (by omega)),Nat.mod_add_div y q⟩
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rwa [Nat.pow_succ] at hy

/-- One test sequence catches every member of the family. -/
theorem exists_test (hq : 0 < q) (bound : B*(q-1)^n < q^n)
    (f : Nat → Nat → Nat) (hf : ∀ x i, f x i < q) :
    ∃ test : Nat → Nat, (∀ i, test i < q) ∧
      ∀ x < B, ∃ i < n, test i = f x i := by
  let bad := (List.range B).flatMap (fun x => misses q (f x) n)
  have count : bad.length = B*(q-1)^n := by
    simp [bad,List.length_flatMap,fun x => size (hf x) n,List.map_const',
      List.sum_replicate_nat]
  apply Classical.byContradiction
  intro no
  have all : List.range (q^n) ⊆ bad := by
    intro y hy
    apply Classical.byContradiction
    intro good
    apply no
    refine ⟨letter q y,letter_lt hq y,?_⟩
    intro x hx
    apply Classical.byContradiction
    intro miss
    exact good (List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,
      avoids hq (List.mem_range.mp hy) (fun i hi e => miss ⟨i,hi,e⟩)⟩)
  have := List.nodup_range.length_le_of_subset all
  rw [List.length_range,count] at this
  omega

private theorem linear (a n : Nat) : (a+n)*a^n ≤ a*(a+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (a+(n+1))*a ≤ (a+n)*(a+1) := by
      rw [← Nat.add_assoc, Nat.add_mul (a+n), Nat.mul_add]
      omega
    calc
      _ = (a+(n+1))*a*a^n := by rw [Nat.pow_succ'];ac_rfl
      _ ≤ (a+n)*(a+1)*a^n := Nat.mul_le_mul_right _ e
      _ = (a+n)*a^n*(a+1) := by ac_rfl
      _ ≤ a*(a+1)^n*(a+1) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ];ac_rfl

private theorem half (hq : 0 < q) : 2*(q-1)^q ≤ q^q := by
  rcases q with _ | a
  · omega
  by_cases ha : a=0
  · subst a;decide
  have e := linear a (a+1)
  rw [Nat.add_sub_cancel]
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < a)
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : a*2 ≤ a+(a+1))) e

theorem fits (hq : 0 < q) (hb : B < 2^t) : B*(q-1)^(q*t) < q^(q*t) := by
  have e : 2^t*(q-1)^(q*t) ≤ q^(q*t) := by
    rw [Nat.pow_mul,Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (half hq) _
  by_cases hp : (q-1)^(q*t) = 0
  · rw [hp,Nat.mul_zero]
    exact Nat.pow_pos hq
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb (by omega)) e

/-- An explicit number of positions for tests of H-symbol blocks.
The parameters C,d bound the family size at scale k by C^((k+2)^d). -/
def depth (C d H q : Nat) := 2^(H*q*(C.log2+2)+d+6)

def slots (C d q k : Nat) := q*((C.log2+1)*(k+2)^d+1)

theorem enough (C d H : Nat) (hq : 0 < q) :
    let k := depth C d H q
    let N := slots C d q k
    0 < N ∧ H*N ≤ 2^k ∧ C^((k+2)^d)*(q-1)^N < q^N := by
  let k := depth C d H q
  let z := (k+2)^d
  have hz : 0 < z := Nat.pow_pos (by omega)
  refine ⟨Nat.mul_pos hq (Nat.succ_pos _),?_,?_⟩
  · have e := Rules.QuotientCode.small (H*q*(C.log2+2)) d (Nat.le_refl k)
    change H*(q*((C.log2+1)*z+1)) ≤ 2^k
    apply Nat.le_trans _ e
    rw [← Nat.mul_assoc,Nat.mul_assoc (H*q)]
    apply Nat.mul_le_mul_left
    change (C.log2+1)*z+1 ≤ (C.log2+2)*z
    rw [Nat.succ_mul (C.log2+1)]
    omega
  apply fits hq
  have e := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := C))) z
  rw [← Nat.pow_mul] at e
  exact Nat.lt_of_le_of_lt e (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

end IMark.Driven.ProbeCover
