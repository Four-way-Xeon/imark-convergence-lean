import IMark.Research.ProbeShort

/-!
# Compressing overlapping memories in periodic probes

H successive rows of a real target contain two streams of H+w−1 digits
and one stream of H digits. Encoding these streams directly changes the
block alphabet size from r^((2w+1)H) to r^(3H+2w−2). A single alphabet
symbol still recovers every memory and every target in its block.

The guaranteed period never increases and strictly decreases for w ≥ 2.
After computing the table, we can also omit the unused padding. Both
versions satisfy the same plan specification, including its quantifiers
over all starts and legal plays. Synthetic target enumeration may still
be prohibitively large.
-/

namespace IMark.Driven.Rules.Overlap

open ProbeCover ProbeDecoder

variable {R : Rules} {H k n a b i j c : Nat} {f g p X : Nat → Nat}

/-- The union of H consecutive width-w memories. -/
def span (R : Rules) (H : Nat) := H-1+R.w

def width (R : Rules) (H : Nat) := span R H + span R H + H

def alphabet (R : Rules) (H : Nat) := R.radix ^ width R H

/-- For each play, take the first digit of each memory except the last,
then all digits of the last memory. Append H target digits. -/
def digit (R : Rules) (H : Nat) (X : Nat → Nat) (i : Nat) :=
  let m := span R H
  if i < m then
    let u := min i (H-1)
    R.atDigit (R.first X u) (i-u)
  else if i < m+m then
    let u := min (i-m) (H-1)
    R.atDigit (R.second X u) (i-m-u)
  else R.target X (i-(m+m)) % R.radix

def pack (R : Rules) (H : Nat) (X : Nat → Nat) :=
  block R.radix (digit R H X) (width R H)

private theorem digit_lt (R : Rules) (H : Nat) (X : Nat → Nat) (i : Nat) :
    digit R H X i < R.radix := by
  unfold digit
  dsimp only
  split
  · exact R.atDigit_lt _ _
  split
  · exact R.atDigit_lt _ _
  exact Nat.mod_lt _ R.radix_pos

theorem pack_lt (R : Rules) (H : Nat) (X : Nat → Nat) :
    pack R H X < alphabet R H := block_lt (digit_lt R H X) _

def unpack (R : Rules) (H z i : Nat) :=
  let m := span R H
  let v := letter R.radix z
  R.pairAt i v (fun j => v (m+j)) + R.pairSize * v (m+m+i)

theorem unpack_lt (R : Rules) (H z i : Nat) :
    unpack R H z i < R.testSize :=
  IMark.Long.Complexity.pair_lt (R.pairAt_lt _ _ _) (letter_lt R.radix_pos _ _)

private theorem entry (eq : X i = R.pairAt a f g + R.pairSize * c) :
    R.first X i = R.frame a f ∧ R.second X i = R.frame a g ∧ R.target X i = c := by
  have both : R.probePair X i = R.pairAt a f g := by
    rw [probePair,eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (R.pairAt_lt _ _ _)]
  have one : R.first X i = R.frame a f := by rw [first,both,lowerMemory_pair]
  refine ⟨one,?_,?_⟩
  · rw [second,both,pairAt,Nat.add_mul_div_left _ _ R.memory_pos,
      Nat.div_eq_of_lt (R.frame a f).isLt,Nat.zero_add]
    exact Fin.ext (Nat.mod_eq_of_lt (R.frame a g).isLt)
  rw [target,eq,Nat.add_mul_div_left _ _ R.pairSize_pos,Nat.div_eq_of_lt (R.pairAt_lt _ _ _),
    Nat.zero_add]

private theorem read_memories (hH : 0 < H) (hf : R.Legal a f) (hg : R.Legal a g)
    (rows : ∀ i < H, X i = R.pairAt (a+i) f g + R.pairSize * p (b+i))
    (hi : i < span R H) :
    digit R H X i = f (a+i) ∧ digit R H X (span R H+i) = g (a+i) := by
  let u := min i (H-1)
  have hu : u < H := by unfold u; omega
  have hu' : u ≤ i := Nat.min_le_left _ _
  have positive := R.positive
  have small : i-u < R.w := by unfold u; unfold span at hi; omega
  obtain ⟨one,two,_⟩ := entry (rows u hu)
  have fm := R.frame_matches (a := a+u) (fun y h => R.digit_lt (m := y) hf (by omega)) (i-u) small
  have gm := R.frame_matches (a := a+u) (fun y h => R.digit_lt (m := y) hg (by omega)) (i-u) small
  have eq : a+u+(i-u) = a+i := by omega
  unfold digit
  dsimp only
  rw [ite_eq_left hi,ite_eq_right (by omega : ¬ span R H+i < span R H),
    ite_eq_left (by omega : span R H+i < span R H+span R H),Nat.add_sub_cancel_left]
  change R.atDigit (R.first X u) (i-u) = _ ∧ R.atDigit (R.second X u) (i-u) = _
  rw [one,two,fm,gm,eq]
  exact ⟨rfl,rfl⟩

/-- The code is exact for genuine memory pairs and an independent third
play. We impose no consistency requirement on synthetic target rows. -/
theorem unpack_pack (hf : R.Legal a f) (hg : R.Legal a g) (hp : R.Legal b p)
    (rows : ∀ i < H, X i = R.pairAt (a+i) f g + R.pairSize * p (b+i))
    (hi : i < H) : unpack R H (pack R H X) i = X i := by
  let m := span R H
  let z := pack R H X
  let v := letter R.radix z
  have dig (j) (hj : j < m+m+H) : v j = digit R H X j :=
    letter_block (digit_lt R H X) j hj
  have both (j) (hj : j < m) : v j = f (a+j) ∧ v (m+j) = g (a+j) := by
    rw [dig _ (by omega),dig _ (by omega)]
    exact read_memories (by omega) hf hg rows hj
  have bounded (j) (hj : j < R.w) : i+j < m := by unfold m span; omega
  have left : R.frame i v = R.frame (a+i) f := by
    apply R.encode_eq
    intro j hj
    rw [Nat.add_assoc]
    exact (both _ (bounded j hj)).1
  have right : R.frame i (fun j => v (m+j)) = R.frame (a+i) g := by
    apply R.encode_eq
    intro j hj
    rw [Nat.add_assoc a]
    exact (both _ (bounded j hj)).2
  have target : v (m+m+i) = p (b+i) := by
    rw [dig _ (by omega)]
    change (if m+m+i < m then _ else if m+m+i < m+m then _
      else R.target X (m+m+i-(m+m)) % R.radix) = _
    rw [ite_eq_right (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left,
      (entry (rows i hi)).2.2,Nat.mod_eq_of_lt (R.digit_lt hp (by omega : b ≤ b+i))]
  change R.pairAt i v (fun j => v (m+j)) + R.pairSize*v (m+m+i) = X i
  rw [rows _ hi,pairAt,left,right,target]
  rfl

def groups (R : Rules) (H k x j : Nat) :=
  pack R H (fun i => candidate R k x (j*H+i))

/-- The list returned by the generator. Each entry represents H starts.
The implicit suffix of zeros has length n minus the stored length. -/
def data (R : Rules) (H k n : Nat) :=
  Greedy.word (alphabet R H) (groups R H k) (List.range (capacity R k)) 0 n

def schedule (R : Rules) (H n : Nat) (w : List Nat) (i : Nat) :=
  unpack R H (Greedy.read w ((i/H)%n)) (i%H)

theorem periodic (R : Rules) {H : Nat} (hH : 0 < H) (n : Nat) (w : List Nat) :
    Periodic (schedule R H n w) (H*n) := by
  intro i
  unfold schedule
  rw [Nat.add_mul_div_left _ _ hH,Nat.add_mod_right,Nat.add_mul_mod_self_left]

private theorem lookup (R : Rules) (w : List Nat) (hi : i < H) (hj : j < n) :
    schedule R H n w (j*H+i) = unpack R H (Greedy.read w j) i := by
  have hH : 0 < H := by omega
  rw [schedule,Nat.add_comm (j*H),Nat.add_mul_div_right _ _ hH,Nat.div_eq_of_lt hi,
    Nat.zero_add,Nat.mod_eq_of_lt hj,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]

private theorem length_le (q : Nat) (F : Nat → Nat → Nat) (xs : List Nat) (i n : Nat) :
    (Greedy.word q F xs i n).length ≤ n := by
  induction n generalizing i xs with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Greedy.word]
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih _ _)

/-- If a row has a hit anywhere in the padded word, then it was
already hit at a stored position. Padding begins only with no rows left. -/
private theorem before_padding {q x : Nat} {F : Nat → Nat → Nat} {xs : List Nat}
    (hx : x ∈ xs) (hj : j < n)
    (eq : Greedy.read (Greedy.word q F xs i n) j = F x (i+j)) :
    ∃ t < (Greedy.word q F xs i n).length,
      Greedy.read (Greedy.word q F xs i n) t = F x (i+t) := by
  induction n generalizing i j xs with
  | zero => omega
  | succ n ih =>
    have nonempty : xs.isEmpty = false := by cases xs <;> simp_all
    rw [Greedy.word,nonempty] at eq ⊢
    let v := Greedy.choice q F i xs
    by_cases hit : F x i = v
    · exact ⟨0,by simp,by simp [Greedy.read,hit,v]⟩
    cases j with
    | zero => exact False.elim (hit (by simpa [Greedy.read,v] using eq.symm))
    | succ j =>
      have mem : x ∈ Greedy.keep F i xs v := List.mem_filter.mpr ⟨hx,by simp [hit]⟩
      obtain ⟨t,lo,e⟩ := ih (i := i+1) (j := j) mem (by omega)
        (by rw [show i+1+j = i+(j+1) by omega]; simpa [Greedy.read,v] using eq)
      refine ⟨t+1,Nat.succ_lt_succ lo,?_⟩
      rw [show i+(t+1)=i+1+t by omega]
      simpa [Greedy.read,v] using e

private theorem hits (count : capacity R k * (alphabet R H-1)^n < (alphabet R H)^n) :
    ∀ x < capacity R k, ∃ j < n, Greedy.read (data R H k n) j = groups R H k x j := by
  have hq : 0 < alphabet R H := Nat.pow_pos R.radix_pos
  have valid (x j) : groups R H k x j < alphabet R H := pack_lt _ _ _
  intro x hx
  obtain ⟨j,hj,hit⟩ := Greedy.covers (n := n) (xs := List.range (capacity R k)) hq valid
    (by rwa [List.length_range]) 0 x (List.mem_range.mpr hx)
  rw [Nat.zero_add] at hit
  exact ⟨j,hj,hit⟩

private theorem plan_with {w : List Nat} (wide : R.w ≤ H) (hn : 0 < n) (space : H*n ≤ 2^k)
    (all : ∀ x < capacity R k, ∃ j < n, Greedy.read w j = groups R H k x j) :
    R.Plan H (H*n) (schedule R H n w) := by
  have hH := Nat.lt_of_lt_of_le R.positive wide
  have hw := Nat.le_trans wide (Nat.le_trans (Nat.le_mul_of_pos_right H hn) space)
  have per := periodic R hH n w
  have hP := Nat.mul_pos hH hn
  refine ⟨wide,hP,per,fun i => unpack_lt _ _ _ _,?_⟩
  intro a f g hf hg b p hp
  obtain ⟨z,_,start,finish⟩ := aligned hP a
  let d := H*n*z-a
  have eq : a+d=H*n*z := by unfold d; omega
  obtain ⟨x,hx,pattern⟩ := ProbeDecoder.covers hw (hf.later start) (hg.later start)
    (hp.later (Nat.le_add_right b d))
  obtain ⟨j,hj,hit⟩ := all x hx
  have inside : j*H+H ≤ H*n := by
    rw [← Nat.succ_mul,Nat.mul_comm H]
    exact Nat.mul_le_mul_right _ hj
  let X := fun i => candidate R k x (j*H+i)
  have row (i) (hi : i < H) : X i = R.pairAt (H*n*z+j*H+i) f g +
      R.pairSize * p (b+d+j*H+i) := by
    rw [Nat.add_assoc (H*n*z),Nat.add_assoc (b+d)]
    exact pattern _ (by omega : j*H+i < 2^k)
  refine ⟨d+j*H,by omega,?_⟩
  intro i hi
  have stored : Greedy.read w j = pack R H X := hit
  have matchRow := unpack_pack (hf.later (by omega : a ≤ H*n*z+j*H))
    (hg.later (by omega)) (hp.later (by omega : b ≤ b+d+j*H)) row hi
  rw [show a+(d+j*H)+i=H*n*z+(j*H+i) by omega,
      show b+(d+j*H)+i=b+d+j*H+i by omega,per.repeat z _,lookup R _ hi hj,
      stored,matchRow,row i hi,Nat.add_assoc (H*n*z)]

theorem plan (wide : R.w ≤ H) (hn : 0 < n) (space : H*n ≤ 2^k)
    (count : capacity R k * (alphabet R H-1)^n < (alphabet R H)^n) :
    R.Plan H (H*n) (schedule R H n (data R H k n)) :=
  plan_with wide hn space (hits count)

def depth (R : Rules) (H : Nat) :=
  Short.depth (coefficient R) R.D.length H (alphabet R H)

def slots (R : Rules) (H : Nat) :=
  Short.samples (coefficient R) R.D.length (alphabet R H) (depth R H)

def period (R : Rules) (H : Nat) := H*slots R H

def table (R : Rules) (H : Nat) :=
  schedule R H (slots R H) (data R H (depth R H) (slots R H))

theorem table_ok (R : Rules) (wide : R.w ≤ H) :
    R.Plan H (period R H) (table R H) := by
  have hq : 0 < alphabet R H := Nat.pow_pos R.radix_pos
  have hn : 0 < slots R H :=
    Nat.mul_pos hq (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
  exact plan wide hn Short.space (Short.count hq)

theorem uniform_iff (R : Rules) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.BitTest (table R R.w) T :=
  (table_ok R (Nat.le_refl _)).iff_bitTest

theorem pointwise_iff (R : Rules) (truth : Bool) :
    ProbeWindows.Pointwise R ↔
      ∀ a, ∃ t, ∀ T, t ≤ T → ProbeWindows.Bit R (table R R.w) truth a T :=
  ProbeWindows.pointwise_iff_eventual (table_ok R (Nat.le_refl _)) truth

/-- Comparison with the uncompressed alphabet. -/
theorem width_le (R : Rules) (hH : 0 < H) : width R H ≤ (R.w+R.w+1)*H := by
  have hw := R.positive
  have le := Nat.mul_le_mul_left (R.w-1) (show 1 ≤ H by omega)
  rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at le
  have hi := Nat.le_mul_of_pos_left H hw
  unfold width span
  rw [Nat.succ_mul,Nat.add_mul]
  omega

private theorem raw (R : Rules) (H : Nat) :
    R.testSize^H = R.radix^((R.w+R.w+1)*H) := by
  rw [testSize,pairSize,memories,← Nat.pow_add,← Nat.pow_succ,← Nat.pow_mul]

theorem alphabet_le (R : Rules) (hH : 0 < H) : alphabet R H ≤ R.testSize^H := by
  rw [raw]
  exact Nat.pow_le_pow_right R.radix_pos (width_le R hH)

theorem alphabet_lt (R : Rules) (hw : 1 < R.w) (hH : 1 < H) :
    alphabet R H < R.testSize^H := by
  have steps : 0 < R.S.length := List.length_pos_of_mem R.largest
  have hr : 1 < R.radix := by unfold radix; omega
  rw [raw]
  apply Nat.pow_lt_pow_right hr
  have lt := Nat.mul_lt_mul_of_pos_left hH (by omega : 0 < R.w-1)
  rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at lt
  unfold width span
  rw [Nat.succ_mul,Nat.add_mul]
  omega

theorem depth_le (R : Rules) (hH : 0 < H) : depth R H ≤ R.shortDepth H := by
  apply Short.minimal
  apply Nat.le_trans _ Short.space
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (alphabet_le R hH))

theorem period_le (R : Rules) (wide : R.w ≤ H) : period R H ≤ R.shortPeriod H := by
  have hH := Nat.lt_of_lt_of_le R.positive wide
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (alphabet_le R hH)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (depth_le R hH) 2) _)

theorem period_lt (R : Rules) (wide : R.w ≤ H) (hw : 1 < R.w) :
    period R H < R.shortPeriod H := by
  have hH := Nat.lt_of_lt_of_le R.positive wide
  apply Nat.mul_lt_mul_of_pos_left _ hH
  let m := (coefficient R).log2+1
  have pos : 0 < m*(depth R H+2)^R.D.length :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega))
  apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right
    (alphabet_lt R hw (by omega : 1 < H)) pos)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (depth_le R hH) 2) _))

open ShortExamples

theorem first_parameters :
    width game14 4 = 18 ∧ depth game14 4 = 62 ∧ period game14 4 = 4125000000000000000 := by
  decide +kernel

theorem second_parameters :
    width game23 3 = 13 ∧ depth game23 3 = 49 ∧ period game23 3 = 504832763671875 := by
  decide +kernel

/-- Only blocks selected before the uncovered list became empty. -/
def stored (R : Rules) (H : Nat) := data R H (depth R H) (slots R H)

def used (R : Rules) (H : Nat) := max 1 (stored R H).length

def trimmed (R : Rules) (H : Nat) := schedule R H (used R H) (stored R H)

theorem used_le (R : Rules) (H : Nat) : used R H ≤ slots R H := by
  have hq : 0 < alphabet R H := Nat.pow_pos R.radix_pos
  have hn : 0 < slots R H :=
    Nat.mul_pos hq (Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by omega)))
  have hl : (stored R H).length ≤ slots R H := length_le _ _ _ _ _
  exact Nat.max_le.mpr ⟨hn,hl⟩

theorem trimmed_ok (R : Rules) (wide : R.w ≤ H) :
    R.Plan H (H*used R H) (trimmed R H) := by
  have hq : 0 < alphabet R H := Nat.pow_pos R.radix_pos
  have cut : H * used R H ≤ 2^(depth R H) :=
    Nat.le_trans (Nat.mul_le_mul_left H (used_le R H)) Short.space
  apply plan_with wide (Nat.le_max_left _ _) cut
  intro x hx
  have count : capacity R (depth R H) * (alphabet R H-1)^slots R H <
      (alphabet R H)^slots R H := Short.count hq
  obtain ⟨j,hj,hit⟩ := hits count _ hx
  obtain ⟨t,ht,e⟩ := before_padding (q := alphabet R H) (F := groups R H (depth R H))
    (i := 0) (List.mem_range.mpr hx) hj (by rwa [Nat.zero_add])
  rw [Nat.zero_add] at e
  exact ⟨t,Nat.lt_of_lt_of_le ht (Nat.le_max_right _ _),e⟩

theorem uniform_iff_trimmed (R : Rules) :
    (∃ c, R.PaperBound c) ↔ ∃ T, R.BitTest (trimmed R R.w) T :=
  (trimmed_ok R (Nat.le_refl _)).iff_bitTest

end IMark.Driven.Rules.Overlap
