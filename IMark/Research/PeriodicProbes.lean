import IMark.Research.ProbePlan
import IMark.Research.WindowCode

/-!
# One Boolean comparison per start for every finite i-Mark game

Fix a single periodic table before choosing the observation delay.
At each start a the table prescribes two initial memories and one digit h.
Clip each initial guess to its legal range, then compute the plays F,G.
The test for a delay T is a single equivalence at each start:

    F(a+T) = h  ↔  G(a+T) = h.

A paper bound T implies this test. If the test holds at all starts,
T+2P is a paper bound, with P the table period. One may also use just
the first prescribed guess and compare its bit to the true outcome
for the selected digit. The test uses no promise of automaticity.

The period estimate proves existence and is not intended as a practical
search cutoff. There remains an infinite quantifier over starts.
-/

namespace IMark.Driven.Rules

open WindowCode

variable {R : Rules} {a b n T H P L p : Nat} {f g table : Nat → Nat}

/-- The first component of a table entry is the index of a memory pair. -/
def probePair (R : Rules) (table : Nat → Nat) (a : Nat) := table a % R.pairSize

/-- Target of the two Boolean tests. -/
def target (R : Rules) (table : Nat → Nat) (a : Nat) := table a / R.pairSize

def first (R : Rules) (table : Nat → Nat) (a : Nat) := R.lowerMemory (R.probePair table a)

def second (R : Rules) (table : Nat → Nat) (a : Nat) :=
  R.lowerMemory (R.probePair table a / R.memories)

/-- The memory digit is clipped to the number of moves at the heap. -/
def seeded (R : Rules) (a : Nat) (x : Fin R.memories) :=
  R.raw a (fun n => min (R.atDigit x (n-a)) (R.moves n).length)

theorem seeded_legal (R : Rules) (a : Nat) (x : Fin R.memories) :
    R.Legal a (R.seeded a x) := by
  refine ⟨R.raw_follows _ _,?_⟩
  intro n _ hn
  rw [seeded,R.raw_seed _ hn]
  exact Nat.min_le_right _ _

private theorem settled (hf : R.Legal a f) (hg : R.Legal a g) (hb : a ≤ b)
    (e : ∀ i < R.w, f (b+i) = g (b+i)) (hn : b ≤ n) : f n = g n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : b+R.w ≤ n
    · rw [hf.1 _ (by omega),hg.1 _ (by omega)]
      have steps : R.S.map (fun s => f (n-s)) = R.S.map (fun s => g (n-s)) := by
        apply List.map_congr_left
        intro s hs
        obtain ⟨_,_⟩ := R.steps_le s hs
        exact ih _ (by omega) (by omega)
      rw [steps]
    have eq := e (n-b) (by omega)
    rwa [Nat.add_sub_of_le hn] at eq

/-- A captured entering memory reproduces the entire later play. -/
theorem seeded_frame (hf : R.Legal a f) (hn : a ≤ n) :
    R.seeded a (R.frame a f) n = f n := by
  apply settled (R.seeded_legal _ _) hf (Nat.le_refl _) _ hn
  intro i hi
  have e := R.frame_matches (fun _ => R.digit_lt hf) i hi
  rw [seeded,R.raw_seed _ (by omega : a+i < a+R.w),Nat.add_sub_cancel_left,e,
    Nat.min_eq_left (hf.2 (a+i) (by omega) (by omega))]

def leftPlay (R : Rules) (table : Nat → Nat) (a : Nat) :=
  R.seeded a (R.first table a)

def rightPlay (R : Rules) (table : Nat → Nat) (a : Nat) :=
  R.seeded a (R.second table a)

/-- One bit from each prescribed play, compared at a single heap. -/
def BitTest (R : Rules) (table : Nat → Nat) (T : Nat) : Prop :=
  ∀ a, (R.leftPlay table a (a+T) = R.target table a ↔
    R.rightPlay table a (a+T) = R.target table a)

/-- One prescribed play compared to the actual value through a single bit. -/
def TrueBitTest (R : Rules) (table : Nat → Nat) (T : Nat) : Prop :=
  ∀ a, (R.leftPlay table a (a+T) = R.target table a ↔
    R.value (a+T) = R.target table a)

theorem Plan.target_lt (h : R.Plan H P table) (a : Nat) :
    R.target table a < R.radix := by
  apply (Nat.div_lt_iff_lt_mul R.pairSize_pos).mpr
  rw [Nat.mul_comm]
  exact h.valid _

private theorem unpack_entry (e : table a = R.pairAt a f g + R.pairSize*b) :
    R.first table a = R.frame a f ∧ R.second table a = R.frame a g ∧
    R.target table a = b := by
  have hp : R.probePair table a = R.pairAt a f g := by
    rw [probePair,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (R.pairAt_lt _ _ _)]
  constructor
  · rw [first,hp,lowerMemory_pair]
  constructor
  · rw [second,hp,pairAt,Nat.add_mul_div_left _ _ R.memory_pos,
      Nat.div_eq_of_lt (R.frame a f).isLt,Nat.zero_add]
    exact Fin.ext (Nat.mod_eq_of_lt (R.frame a g).isLt)
  rw [target,e,Nat.add_mul_div_left _ _ R.pairSize_pos,Nat.div_eq_of_lt (R.pairAt_lt _ _ _),
    Nat.zero_add]

/-- The table captures any pair and, independently, the output of its
first member at the desired delay. The delay is not part of the table. -/
theorem Plan.capture (h : R.Plan H P table) (hf : R.Legal a f) (hg : R.Legal a g)
    (T : Nat) :
    ∃ b, a ≤ b ∧ b+H ≤ a+2*P ∧ ∀ i < H,
      R.target table (b+i) = f (b+i+T) ∧
      ∀ n, b+i ≤ n →
        R.leftPlay table (b+i) n = f n ∧ R.rightPlay table (b+i) n = g n := by
  obtain ⟨d,hd,hit⟩ := h.covers a f g hf hg (a+T) f (hf.later (by omega))
  refine ⟨a+d,by omega,by omega,?_⟩
  intro i hi
  obtain ⟨left,right,test⟩ := unpack_entry (hit i hi)
  refine ⟨test.trans (congrArg f (by omega)),?_⟩
  intro n hn
  rw [leftPlay,rightPlay,left,right]
  exact ⟨seeded_frame (hf.later (by omega)) hn,seeded_frame (hg.later (by omega)) hn⟩

private theorem Plan.width (h : R.Plan H P table) : R.w ≤ 2*P := by
  obtain ⟨_,h₁,_⟩ := h.covers _ _ _ (R.true_legal 0) (R.true_legal 0) _ _ (R.true_legal 0)
  have := h.large
  omega

theorem PaperBound.bitTest (h : R.PaperBound T) (table : Nat → Nat) : R.BitTest table T := by
  intro a
  rw [leftPlay,rightPlay,R.tail h (R.seeded_legal _ _) (R.seeded_legal _ _) (Nat.le_refl _)]

theorem PaperBound.trueBitTest (h : R.PaperBound T) (table : Nat → Nat) :
    R.TrueBitTest table T := by
  intro a
  rw [leftPlay,R.tail h (R.seeded_legal _ _) (R.true_legal _) (Nat.le_refl _)]

private theorem recover (h : R.Plan H P table) (hf : R.Legal a f) (hg : R.Legal a g)
    (ht : ∀ x, R.leftPlay table x (x+T) = R.target table x →
      R.rightPlay table x (x+T) = R.target table x)
    (hn : a+(T+2*P) ≤ n) : f n = g n := by
  obtain ⟨b,hb,size,hit⟩ := h.capture hf hg T
  apply settled hf hg (by omega : a ≤ b+T) _ (by omega)
  intro i hi
  obtain ⟨target,both⟩ := hit i (Nat.lt_of_lt_of_le hi h.large)
  obtain ⟨left,right⟩ := both (b+i+T) (by omega)
  rw [show b+T+i=b+i+T by omega]
  exact target.symm.trans ((ht _ (left.trans target.symm)).symm.trans right)

theorem Plan.of_bitTest (h : R.Plan H P table) (test : R.BitTest table T) :
    R.PaperBound (T+2*P) := by
  refine ⟨Nat.le_trans h.width (by omega),?_⟩
  intro a f g hf hg n hn _
  exact recover h hf hg (fun x => (test x).mp) hn

theorem Plan.of_trueBitTest (h : R.Plan H P table) (test : R.TrueBitTest table T) :
    R.PaperBound (T+2*P) := by
  refine ⟨Nat.le_trans h.width (by omega),?_⟩
  intro a f g hf hg n hn _
  have equal {f} (hf : R.Legal a f) : f n = R.value n := by
    obtain ⟨b,hb,size,hit⟩ := h.capture hf (R.true_legal _) T
    apply settled hf (R.true_legal _) (by omega : a ≤ b+T) _ (by omega)
    intro i hi
    obtain ⟨target,both⟩ := hit i (Nat.lt_of_lt_of_le hi h.large)
    have left := (both (b+i+T) (by omega)).1
    rw [show b+T+i=b+i+T by omega]
    exact target.symm.trans ((test _).mp (left.trans target.symm)).symm
  exact (equal hf).trans (equal hg).symm

theorem Plan.iff_bitTest (h : R.Plan H P table) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.BitTest table T :=
  ⟨fun ⟨_,hc⟩ => ⟨_,hc.bitTest table⟩,fun ⟨_,ht⟩ => ⟨_,h.of_bitTest ht⟩⟩

theorem Plan.iff_trueBitTest (h : R.Plan H P table) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.TrueBitTest table T :=
  ⟨fun ⟨_,hc⟩ => ⟨_,hc.trueBitTest table⟩,fun ⟨_,ht⟩ => ⟨_,h.of_trueBitTest ht⟩⟩

/-- Existence of a single prescribed periodic table for both criteria. -/
theorem periodic_bit_criterion (R : Rules) :
    ∃ table, R.Plan R.w (R.probePeriod R.w) table ∧
      ((∃ c, R.PaperBound c) ↔ ∃ T, R.BitTest table T) ∧
      ((∃ c, R.PaperBound c) ↔ ∃ T, R.TrueBitTest table T) := by
  obtain ⟨table,h⟩ := R.exists_plan (Nat.le_refl _)
  exact ⟨table,h,h.iff_bitTest,h.iff_trueBitTest⟩

/-! ## The actual proposed guesses, after clipping -/

private theorem divisions_period {D : List Nat} (hn : 0 < n) (h : ∀ d ∈ D, d ∣ P) :
    (divisions D (n+P)).length = (divisions D n).length := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    have e := ih (fun t ht => h t (by simp [ht]))
    have eq : d ∣ n+P ↔ d ∣ n := Nat.dvd_add_left (h d (by simp))
    unfold divisions at e ⊢
    rw [List.filterMap_cons,List.filterMap_cons]
    simp only [hn,show 0 < n+P by omega,eq,true_and] at e ⊢
    by_cases hd : 1 < d ∧ d ∣ n
    · simp [hd,e]
    simp [hd,e]

private theorem move_period (R : Rules) (hn : R.w ≤ n) (P : Nat) :
    (R.moves (n+P*R.D.prod)).length = (R.moves n).length := by
  have := R.positive
  rw [R.all_moves (by omega),R.all_moves hn,List.length_append,List.length_append,
    List.length_map,List.length_map,divisions_period (by omega)
      (fun _ hd => Nat.dvd_mul_left_of_dvd (QuotientCode.divides hd) _)]

/-- The clipped initial guesses themselves are periodic from start w on,
with period P · product(D). The table needs no clipping for its target. -/
theorem Plan.seed_period (h : R.Plan H P table) (ha : R.w ≤ a) :
    let Q := P*R.D.prod
    0 < Q ∧ R.target table (a+Q) = R.target table a ∧ ∀ i < R.w,
      R.leftPlay table (a+Q) (a+Q+i) = R.leftPlay table a (a+i) ∧
      R.rightPlay table (a+Q) (a+Q+i) = R.rightPlay table a (a+i) := by
  let Q := P*R.D.prod
  have e : table (a+Q) = table a := by rw [Nat.add_comm]; exact h.period.repeat _ _
  refine ⟨Nat.mul_pos h.positive (QuotientCode.pos R),by unfold target;rw [e],?_⟩
  intro i hi
  have same (x : Fin R.memories) : R.seeded (a+Q) x (a+Q+i) = R.seeded a x (a+i) := by
    rw [seeded,R.raw_seed _ (by omega : a+Q+i < a+Q+R.w),
      seeded,R.raw_seed _ (by omega : a+i < a+R.w),Nat.add_sub_cancel_left,
      Nat.add_sub_cancel_left,show a+Q+i=a+i+P*R.D.prod by unfold Q;omega,
      move_period R (by omega : R.w ≤ a+i) P]
  unfold leftPlay rightPlay first second probePair
  rw [e]
  exact ⟨same _,same _⟩

/-! ## Two fixed probes for bounded weighted window codes -/

/-- A single weighted code per prescribed play at each start. -/
def CodeTest (R : Rules) (table : Nat → Nat) (T L p : Nat) : Prop :=
  ∀ a, code (R.leftPlay table a) (a+T) L p = code (R.rightPlay table a) (a+T) L p

theorem PaperBound.codeTest (h : R.PaperBound T) (table : Nat → Nat) (L p : Nat) :
    R.CodeTest table T L p := fun a =>
  h.code L p a _ _ (R.seeded_legal _ _) (R.seeded_legal _ _)

private theorem code_eq (h : ∀ m, n ≤ m → f m = g m) (L p : Nat) :
    code f n L p = code g n L p := by
  unfold code
  apply congrArg (· % p)
  induction L generalizing n with
  | zero => rfl
  | succ L ih =>
    rw [weighted,weighted,h n (Nat.le_refl _),ih (n := n+1) (fun _ hm => h _ (by omega))]

def probeWidth (R : Rules) (L : Nat) := R.w+((R.radix-1).log2+1)*L+1

theorem Plan.of_codeTest (h : R.Plan H P table) (wide : R.probeWidth L ≤ H)
    (hp : 3*(R.radix-1) < p) (hl : 2^L%p=2%p) (test : R.CodeTest table T L p) :
    R.PaperBound (T+2*P) := by
  refine ⟨Nat.le_trans h.width (by omega),?_⟩
  intro a f g hf hg n hn _
  obtain ⟨b,hb,size,hit⟩ := h.capture hf hg T
  have eq (i) (hi : i < H) : code f (b+T+i) L p = code g (b+T+i) L p := by
    have e := (hit i hi).2
    rw [show b+T+i=b+i+T by omega]
    exact (code_eq (fun _ hm => (e _ (by omega)).1) L p).symm.trans
      ((test (b+i)).trans (code_eq (fun _ hm => (e _ (by omega)).2) L p))
  apply settled hf hg (by omega : a ≤ b+T) _ (by omega)
  intro i hi
  refine decode hp hl Nat.lt_log2_self ?_ ?_ ?_
  · intro m hm
    have := R.digit_lt hf (by omega : a ≤ m)
    omega
  · intro m hm
    have := R.digit_lt hg (by omega : a ≤ m)
    omega
  intro j hj
  have := Nat.mul_le_mul_right L (Nat.le_of_lt hj)
  unfold probeWidth at wide
  rw [Nat.add_assoc (b+T) i,Nat.add_assoc (b+T) (i+j*L)]
  exact ⟨eq _ (by omega),eq _ (by omega)⟩

theorem Plan.iff_codeTest (h : R.Plan H P table) (wide : R.probeWidth L ≤ H)
    (hp : 3*(R.radix-1) < p) (hl : 2^L%p=2%p) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.CodeTest table T L p :=
  ⟨fun ⟨_,hc⟩ => ⟨_,hc.codeTest table L p⟩,
    fun ⟨_,ht⟩ => ⟨_,h.of_codeTest wide hp hl ht⟩⟩

theorem periodic_code_criterion (R : Rules) (k : Nat) :
    let L := R.codeBits*k+1
    let H := R.probeWidth L
    ∃ table, R.Plan H (R.probePeriod H) table ∧
      ((∃ c, R.PaperBound c) ↔ ∃ T, R.CodeTest table T L (2^R.codeBits-1)) := by
  let L := R.codeBits*k+1
  obtain ⟨table,h⟩ := R.exists_plan (by unfold probeWidth;omega : R.w ≤ R.probeWidth L)
  have hp := R.modulus_bounds.1
  have hs : 0 < R.S.length := List.length_pos_of_mem R.largest
  exact ⟨table,h,h.iff_codeTest (Nat.le_refl _) hp
    (lengths (m := R.codeBits) (by unfold radix at hp;omega) k)⟩

end IMark.Driven.Rules
