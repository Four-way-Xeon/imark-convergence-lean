import IMark.Research.ProbeCover

/-!
# Periodic tables covering pairs of legal plays

A table entry encodes two entering memories and a target Grundy value.
For any H ≥ w a single periodic table, independent of the starts, plays and
test delay, simultaneously reproduces H consecutive entering memory pairs
and H values from a third legal play at an independently chosen position.
A matching interval always occurs within twice the period.

The table is an existence result. Its explicit period estimate is large.
-/

namespace IMark.Driven

open IMark.Long.Complexity

namespace ProbeCover

variable {q n : Nat} {f : Nat → Nat}

def block (q : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + q * block q (fun i => f (i+1)) n

theorem block_lt (hf : ∀ i, f i < q) (n : Nat) : block q f n < q^n := by
  induction n generalizing f with
  | zero => simp [block]
  | succ n ih =>
    rw [block,Nat.pow_succ']
    exact pair_lt (hf 0) (ih (f := fun i => f (i+1)) (fun _ => hf _))

theorem letter_block (hf : ∀ i, f i < q) (i : Nat) (hi : i < n) :
    letter q (block q f n) i = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have hq := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0)
    rcases i with _ | i
    · rw [letter,block,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hf 0)]
    rw [letter,block,Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt (hf 0),Nat.zero_add]
    exact ih (f := fun i => f (i+1)) (fun _ => hf _) _ (by omega)

def Periodic (plan : Nat → Nat) (P : Nat) := ∀ i, plan (i+P) = plan i

theorem Periodic.repeat {plan : Nat → Nat} {P : Nat} (h : Periodic plan P) (x i : Nat) :
    plan (P*x+i) = plan i := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Nat.mul_succ,show P*x+P+i=P*x+i+P by omega,h _]
    exact ih

theorem match_blocks {B H N : Nat} (hq : 0 < q) (hH : 0 < H)
    (bound : B*(q^H-1)^N < (q^H)^N) (words : Nat → Nat → Nat)
    (valid : ∀ x i, words x i < q) :
    ∃ plan : Nat → Nat, (∀ i, plan i < q) ∧ Periodic plan (H*N) ∧
      ∀ x < B, ∃ b, b+H ≤ H*N ∧ ∀ i < H, plan (b+i) = words x (b+i) := by
  let target := fun x j => block q (fun i => words x (j*H+i)) H
  obtain ⟨test,_,hit⟩ := exists_test (Nat.pow_pos hq) bound target
    (fun x j => block_lt (f := fun i => words x (j*H+i)) (fun _ => valid _ _) _)
  let plan := fun n => letter q (test ((n/H)%N)) (n%H)
  refine ⟨plan,fun _ => letter_lt hq _ _,?_,?_⟩
  · intro i
    unfold plan
    rw [Nat.add_mul_div_left _ _ hH,Nat.add_mod_right,Nat.add_mul_mod_self_left]
  intro x hx
  obtain ⟨j,hj,e⟩ := hit x hx
  refine ⟨j*H,?_,?_⟩
  · rw [← Nat.succ_mul,Nat.mul_comm H]
    exact Nat.mul_le_mul_right _ hj
  intro i hi
  unfold plan
  rw [Nat.add_comm (j*H),Nat.add_mul_div_right _ _ hH,Nat.div_eq_of_lt hi,
    Nat.zero_add,Nat.mod_eq_of_lt hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi,e,
    Nat.add_comm i]
  exact letter_block (f := fun i => words x (j*H+i)) (fun _ => valid _ _) _ hi

end ProbeCover

namespace Rules

open ProbeCover

variable {R : Rules} {a b i k H P : Nat} {f g p q : Nat → Nat}

/-- Two entering memories, encoded as one alphabet symbol. -/
def pairAt (R : Rules) (a : Nat) (f g : Nat → Nat) :=
  (R.frame a f).val + R.memories * (R.frame a g).val

def pairSize (R : Rules) := R.memories*R.memories

theorem memory_pos (R : Rules) : 0 < R.memories := Nat.pow_pos R.radix_pos

theorem pairSize_pos (R : Rules) : 0 < R.pairSize :=
  Nat.mul_pos R.memory_pos R.memory_pos

theorem pairAt_lt (R : Rules) (a : Nat) (f g : Nat → Nat) :
    R.pairAt a f g < R.pairSize := pair_lt (R.frame a f).isLt (R.frame a g).isLt

theorem pairAt_eq (h : R.pairAt a f g = R.pairAt b p q) :
    R.frame a f = R.frame b p ∧ R.frame a g = R.frame b q := by
  obtain ⟨e,d⟩ := pair_unique (R.frame a f).isLt (R.frame b p).isLt h
  exact ⟨Fin.ext e,Fin.ext d⟩

namespace Probe

private theorem same (hf : R.Legal a f) (hp : R.Legal b p)
    (he : R.frame a f = R.frame b p)
    (hc : QuotientCode.key R (k+1) a = QuotientCode.key R (k+1) b)
    (hi : i ≤ 2^(k+1)) : f (a+i) = p (b+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : i < R.w
    · have ef := R.frame_matches (fun _ => R.digit_lt hf) i h
      have ep := R.frame_matches (fun _ => R.digit_lt hp) i h
      rw [he] at ef
      exact ef.symm.trans ep
    rw [hf.1 _ (by omega),hp.1 _ (by omega),(QuotientCode.determines hc hi).2]
    have steps : R.S.map (fun s => f (a+i-s)) = R.S.map (fun s => p (b+i-s)) := by
      apply List.map_congr_left
      intro s hs
      obtain ⟨_,_⟩ := R.steps_le s hs
      rw [Nat.add_sub_assoc (by omega : s ≤ i),Nat.add_sub_assoc (by omega : s ≤ i)]
      exact ih (i-s) (by omega) (by omega)
    rw [steps]

def familyBase (R : Rules) := R.pairSize * QuotientCode.base R

private def label (R : Rules) (k a : Nat) (f g : Nat → Nat) :=
  R.pairAt a f g + R.pairSize * QuotientCode.key R (k+1) a

private theorem label_lt (R : Rules) (k a : Nat) (f g : Nat → Nat) :
    label R k a f g < familyBase R ^ ((k+2)^R.D.length) := by
  have direct := pair_lt (R.pairAt_lt a f g) (QuotientCode.key_lt R (k+1) a)
  apply Nat.lt_of_lt_of_le direct
  rw [familyBase,Nat.mul_pow]
  apply Nat.mul_le_mul_right
  exact Nat.le_self_pow (by have := Nat.pow_pos (n := R.D.length) (by omega : 0 < k+2);omega) _

private theorem constant (hf : R.Legal a f) (hg : R.Legal a g)
    (hp : R.Legal b p) (hq : R.Legal b q)
    (h : label R k a f g = label R k b p q)
    (hw : R.w ≤ 2^k) (hi : i < 2^k) :
    R.pairAt (a+i) f g = R.pairAt (b+i) p q := by
  obtain ⟨e,hc⟩ := pair_unique (R.pairAt_lt a f g) (R.pairAt_lt b p q) h
  obtain ⟨e₁,e₂⟩ := pairAt_eq e
  have transfer {f p} (hf : R.Legal a f) (hp : R.Legal b p)
      (h : R.frame a f = R.frame b p) : R.frame (a+i) f = R.frame (b+i) p := by
    apply R.encode_eq
    intro j hj
    rw [Nat.add_assoc,Nat.add_assoc]
    exact same hf hp h hc (by rw [Nat.pow_succ];omega)
  rw [pairAt,pairAt,transfer hf hp e₁,transfer hg hq e₂]

private theorem representative (R : Rules) (k x : Nat) (hw : R.w ≤ 2^k) :
    ∃ w : Nat → Nat, (∀ i, w i < R.pairSize) ∧
      ∀ a f g, R.Legal a f → R.Legal a g → label R k a f g = x →
        ∀ i < 2^k, w i = R.pairAt (a+i) f g := by
  by_cases h : ∃ a f g, R.Legal a f ∧ R.Legal a g ∧ label R k a f g = x
  · obtain ⟨a,f,g,hf,hg,rfl⟩ := h
    exact ⟨fun i => R.pairAt (a+i) f g,fun _ => R.pairAt_lt _ _ _,
      fun _ _ _ hp hq e _ hi => constant hf hg hp hq e.symm hw hi⟩
  exact ⟨fun _ => 0,fun _ => R.pairSize_pos,
    fun _ _ _ hf hg e => False.elim (h ⟨_,_,_,hf,hg,e⟩)⟩

end Probe

theorem Legal.later (hf : R.Legal a f) (hb : a ≤ b) : R.Legal b f := by
  refine ⟨fun n hn => hf.1 _ (by omega),?_⟩
  intro n hn _
  by_cases h : a+R.w ≤ n
  · exact R.follows_le hf.1 h
  exact hf.2 n (by omega) (by omega)

/-- An alphabet symbol consists of two memories and a target digit. -/
def testSize (R : Rules) := R.pairSize * R.radix

def lowerMemory (R : Rules) (x : Nat) : Fin R.memories := ⟨x%R.memories,Nat.mod_lt _ R.memory_pos⟩

theorem lowerMemory_pair (R : Rules) (a : Nat) (f g : Nat → Nat) :
    R.lowerMemory (R.pairAt a f g) = R.frame a f := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt (R.frame a f).isLt)

private def firstDigit (R : Rules) (x : Nat) := R.atDigit (R.lowerMemory x) 0

private theorem firstDigit_pair (hf : R.Legal a f) (g : Nat → Nat) :
    R.firstDigit (R.pairAt a f g) = f a := by
  rw [firstDigit,lowerMemory_pair]
  exact R.frame_matches (fun _ => R.digit_lt hf) 0 R.positive

/-- For a pair of plays at a, and a third play at b, the table hits all
three targets on an entire H-block within the first two periods. -/
structure Plan (R : Rules) (H P : Nat) (table : Nat → Nat) : Prop where
  large : R.w ≤ H
  positive : 0 < P
  period : Periodic table P
  valid : ∀ n, table n < R.testSize
  covers : ∀ a f g, R.Legal a f → R.Legal a g → ∀ b p, R.Legal b p →
    ∃ i, i+H ≤ 2*P ∧ ∀ j < H,
      table (a+i+j) = R.pairAt (a+i+j) f g + R.pairSize * p (b+i+j)

def probePeriod (R : Rules) (H : Nat) :=
  let q := R.testSize^H
  let C := Probe.familyBase R * Probe.familyBase R
  H * slots C R.D.length q (depth C R.D.length H q)

private theorem targets (R : Rules) (k : Nat) (hw : R.w ≤ 2^k) :
    ∃ target : Nat → Nat → Nat, (∀ x i, target x i < R.testSize) ∧
      ∀ a f g, R.Legal a f → R.Legal a g → ∀ b p, R.Legal b p →
        ∃ x < (Probe.familyBase R * Probe.familyBase R)^((k+2)^R.D.length),
          ∀ i < 2^k, target x i = R.pairAt (a+i) f g + R.pairSize * p (b+i) := by
  let B := Probe.familyBase R ^ ((k+2)^R.D.length)
  let path := fun x => Classical.choose (Probe.representative R k x hw)
  have spec := fun x => Classical.choose_spec (Probe.representative R k x hw)
  let target := fun x i => path (x%B) i + R.pairSize * R.firstDigit (path (x/B) i)
  refine ⟨target,fun _ _ => pair_lt ((spec _).1 _) (R.atDigit_lt _ _),?_⟩
  intro a f g hf hg b p hp
  let x := Probe.label R k a f g
  let y := Probe.label R k b p p
  have hx : x < B := Probe.label_lt _ _ _ _ _
  have hy : y < B := Probe.label_lt _ _ _ _ _
  have pos : 0 < B := by omega
  refine ⟨x+B*y,by rw [Nat.mul_pow]; exact pair_lt hx hy,?_⟩
  intro i hi
  have h₁ : path x i = R.pairAt (a+i) f g := (spec x).2 a f g hf hg rfl _ hi
  have h₂ : path y i = R.pairAt (b+i) p p := (spec y).2 b p p hp hp rfl _ hi
  unfold target
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt hx,Nat.zero_add,h₁,h₂,firstDigit_pair (hp.later (Nat.le_add_right b i))]

/-- The schedule is fixed before any delay or pair of guesses is selected. -/
theorem exists_plan (R : Rules) (hH : R.w ≤ H) :
    ∃ table, R.Plan H (R.probePeriod H) table := by
  let q := R.testSize^H
  let C := Probe.familyBase R * Probe.familyBase R
  let k := depth C R.D.length H q
  let N := slots C R.D.length q k
  let P := H*N
  have hq : 0 < R.testSize := Nat.mul_pos R.pairSize_pos R.radix_pos
  have hp : 0 < q := Nat.pow_pos hq
  obtain ⟨hN,space,count⟩ := enough C R.D.length H hp
  have pos := R.positive
  have hH' : 0 < H := by omega
  have hw : R.w ≤ 2^k := Nat.le_trans hH (Nat.le_trans (Nat.le_mul_of_pos_right H hN) space)
  obtain ⟨target,ok,all⟩ := R.targets k hw
  obtain ⟨table,valid,period,hit⟩ := match_blocks hq hH' count target ok
  have hP : 0 < P := Nat.mul_pos hH' hN
  change ∃ table, R.Plan H P table
  refine ⟨table,hH,hP,period,valid,?_⟩
  intro a f g hf hg b p hp'
  obtain ⟨z,_,start,finish⟩ := aligned hP a
  let d := P*z-a
  have eq : a+d=P*z := by unfold d;omega
  obtain ⟨x,hx,pattern⟩ := all _ _ _ (hf.later start) (hg.later start)
    (b+d) p (hp'.later (Nat.le_add_right _ _))
  obtain ⟨c,hc,matchAt⟩ := hit x hx
  change c+H ≤ P at hc
  refine ⟨d+c,by omega,?_⟩
  intro j hj
  have size : P ≤ 2^k := space
  have ht := pattern (c+j) (by omega)
  rw [show a+(d+c)+j = P*z+(c+j) by omega,show b+(d+c)+j=b+d+(c+j) by omega,
    period.repeat z (c+j),matchAt j hj]
  exact ht

end Rules
end IMark.Driven
