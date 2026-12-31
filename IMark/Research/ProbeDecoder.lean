import IMark.Research.PeriodicProbes

/-!
# Effective overapproximation of all finite input words and plays

The existence proof of periodic probes uses representatives of classes
which occur in the real game. This module builds a finite family without
asking whether a class occurs. Decode arbitrary tables of boundary digits
and residues into synthetic division inputs, and run the usual subtraction
recurrence. Every actual pair of legal plays is present in this family.
Spurious words need not be identified or removed.
-/

namespace IMark.Driven.Rules.ProbeDecoder

open IMark.Long.Complexity (pair_lt pair_unique)
open QuotientCode ProbeCover

variable {R : Rules} {D : List Nat} {a b d i k t x : Nat} {f g B : Nat → Nat}

private theorem product_cons {ds : List Nat} {e : Nat} :
    e ∈ products k (d::ds) ↔ ∃ i ≤ k, ∃ t ∈ products k ds, d^i*t = e := by
  simp [products,Nat.lt_succ_iff]

private theorem unit (k : Nat) (D : List Nat) : 1 ∈ products k D := by
  induction D with
  | nil => simp [products]
  | cons d ds ih => exact product_cons.mpr ⟨0,by omega,1,ih,by simp⟩

private theorem widen (h : x ∈ products k D) : x ∈ products (k+1) D := by
  induction D generalizing x with
  | nil => exact h
  | cons a ds ih =>
    obtain ⟨i,hi,t,ht,rfl⟩ := product_cons.mp h
    exact product_cons.mpr ⟨i,by omega,t,ih ht,rfl⟩

private theorem append (hd : d ∈ D) (h : x ∈ products k D) :
    d*x ∈ products (k+1) D := by
  induction D generalizing x with
  | nil => simp at hd
  | cons a ds ih =>
    obtain ⟨i,hi,t,ht,rfl⟩ := product_cons.mp h
    rcases List.mem_cons.mp hd with rfl|hm
    · exact product_cons.mpr ⟨i+1,by omega,t,widen ht,by rw [Nat.pow_succ',Nat.mul_assoc]⟩
    exact product_cons.mpr ⟨i,by omega,d*t,ih hm ht,by ac_rfl⟩

/-- Store an origin's residue and its first w+1 true digits. All calls to
the division rule are at positive offsets from this origin. -/
private def token (R : Rules) (a : Nat) := a%R.D.prod + (R.D.prod+1)*
  block R.radix (fun i => R.value (a+i)) (R.w+1)

private theorem residue_lt (R : Rules) (a : Nat) : a%R.D.prod < R.D.prod+1 :=
  Nat.lt_succ_of_le (Nat.le_of_lt (Nat.mod_lt _ (pos R)))

private theorem token_lt (R : Rules) (a : Nat) : token R a < base R :=
  pair_lt (residue_lt _ _) (block_lt (f := fun i => R.value (a+i))
    (fun _ => R.digit_lt (R.true_legal 0) (Nat.zero_le _)) _)

private def encode (R : Rules) (k a : Nat) :=
  let list := products k R.D
  block (base R) (fun i => token R (a/list.getD i 1)) list.length

private theorem encode_lt (R : Rules) (k a : Nat) : encode R k a < volume R k := by
  unfold volume
  rw [← size]
  exact block_lt (f := fun i => token R (a/(products k R.D).getD i 1)) (fun _ => token_lt _ _) _

/-- Decode any integer as a table indexed by products of divisors. -/
def book (R : Rules) (k z d : Nat) := letter (base R) z ((products k R.D).idxOf d)

private def Correct (R : Rules) (k a : Nat) (B : Nat → Nat) :=
  ∀ d ∈ products k R.D, B d = token R (a/d)

private theorem correct (R : Rules) (k a : Nat) : Correct R k a (book R k (encode R k a)) := by
  intro d hd
  have h := List.idxOf_lt_length_iff.mpr hd
  unfold book encode
  rw [letter_block (f := fun i => token R (a/(products k R.D).getD i 1))
    (fun i => token_lt _ _) _ h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,
    List.getElem_idxOf h]
  rfl

private theorem Correct.shift (h : Correct R (k+1) a B) (hd : d ∈ R.D) :
    Correct R k (a/d) (fun e => B (d*e)) := by
  intro e he
  rw [Nat.div_div_eq_div_mul]
  exact h _ (append hd he)

def residue (R : Rules) (B : Nat → Nat) := B 1 % (R.D.prod+1)

def boundary (R : Rules) (B : Nat → Nat) := letter R.radix (B 1 / (R.D.prod+1))

private theorem Correct.here (h : Correct R k a B) :
    residue R B = a%R.D.prod ∧ ∀ i ≤ R.w, boundary R B i = R.value (a+i) := by
  have he : B 1 = token R a := by simpa using h 1 (unit _ _)
  constructor
  · rw [residue,he,token,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (residue_lt _ _)]
  intro i hi
  rw [boundary,he,token,Nat.add_mul_div_left _ _ (Nat.succ_pos _),
    Nat.div_eq_of_lt (residue_lt _ _),Nat.zero_add]
  exact letter_block (f := fun i => R.value (a+i))
    (fun _ => R.digit_lt (R.true_legal 0) (Nat.zero_le _)) _ (by omega)

/-- Run one row with a prescribed stream of division inputs. -/
def row (R : Rules) (input : Nat → List Nat) (start : Nat → Nat) (i : Nat) : Nat :=
  if i < R.w then start i
  else mex (R.S.attach.map (fun s => row R input start (i-s.val)) ++ input i)
termination_by i
decreasing_by
  obtain ⟨_,_⟩ := R.steps_le s.val s.property
  omega

private theorem row_ok {input : Nat → List Nat} {start : Nat → Nat}
    (hf : R.Legal a f) (init : ∀ i < R.w, start i = f (a+i))
    (given : ∀ i, R.w ≤ i → i ≤ t → input i = R.inputs (a+i))
    (hi : i ≤ t) : row R input start i = f (a+i) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rw [row]
    split
    · exact init _ (by omega)
    rw [hf.1 (a+i) (by omega),given _ (by omega) hi,
      List.attach_map_val (f := fun s => row R input start (i-s))]
    have steps : R.S.map (fun s => row R input start (i-s)) =
        R.S.map (fun s => f (a+i-s)) := by
      apply List.map_congr_left
      intro s hs
      obtain ⟨_,_⟩ := R.steps_le s hs
      rw [Nat.add_sub_assoc (by omega : s ≤ i)]
      exact ih _ (by omega) (by omega)
    rw [steps]

/-- At a given row the child table is read at products multiplied by d. -/
def inputs (R : Rules) (child : (Nat → Nat) → Nat → Nat) (B : Nat → Nat)
    (i : Nat) : List Nat :=
  R.D.filterMap fun d =>
    let r := residue R B % d
    if d ∣ r+i then some (child (fun t => B (d*t)) ((r+i)/d)) else none

def value (R : Rules) : Nat → (Nat → Nat) → Nat → Nat
  | 0,B => boundary R B
  | k+1,B => row R (inputs R (value R k) B) (boundary R B)

private theorem congruent {u v : Nat → Option Nat} (h : ∀ d ∈ D, u d = v d) :
    D.filterMap u = D.filterMap v := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h d (by simp),
      ih fun i hi => h i (by simp [hi])]

private theorem inputs_ok (h : Correct R (k+1) a B)
    (children : ∀ d ∈ R.D, ∀ i ≤ 2^k,
      value R k (fun t => B (d*t)) i = R.value (a/d+i))
    (hw : R.w ≤ i) (hi : i ≤ 2^(k+1)) :
    inputs R (value R k) B i = R.inputs (a+i) := by
  unfold inputs Rules.inputs divisions
  rw [List.map_filterMap]
  apply congruent
  intro d hd
  have hd' := R.divs d hd
  have hp : 0 < d := by omega
  have pos := R.positive
  have e : residue R B%d = a%d := by rw [h.here.1,Nat.mod_mod_of_dvd _ (divides hd)]
  have dvd : d ∣ a%d+i ↔ d ∣ a+i := by
    rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]
  have bound : (a%d+i)/d ≤ 2^k := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [Nat.succ_mul]
    rw [Nat.pow_succ] at hi
    have := Nat.mul_le_mul_left (2^k) hd'
    have := Nat.mod_lt a hp
    omega
  have eq : (a+i)/d = a/d+(a%d+i)/d := by
    calc
      _ = (d*(a/d)+(a%d+i))/d :=
        congrArg (· / d) (by have := Nat.div_add_mod a d;omega)
      _ = _ := Nat.mul_add_div hp _ _
  simp only [e,dvd,hd',show 0 < a+i by omega,true_and]
  split <;> simp [eq,children d hd _ bound]

private theorem value_ok (h : Correct R k a B) (hi : i ≤ 2^k) :
    value R k B i = R.value (a+i) := by
  induction k generalizing a B i with
  | zero =>
    have := R.positive
    exact h.here.2 i (by omega)
  | succ k ih =>
    rw [value]
    exact row_ok (R.true_legal a) (fun _ hi => h.here.2 _ (by omega))
      (fun _ hw hi => inputs_ok h (fun _ hd _ hi => ih (h.shift hd) hi) hw hi) hi

/-- Synthetic play from an arbitrary key and an arbitrary incoming memory. -/
def play (R : Rules) (k z : Nat) (s : Fin R.memories) :=
  row R (inputs R (value R k) (book R (k+1) z)) (R.atDigit s)

private theorem play_ok (hf : R.Legal a f) (hi : i ≤ 2^(k+1)) :
    play R k (encode R (k+1) a) (R.frame a f) i = f (a+i) := by
  have h := correct R (k+1) a
  exact row_ok hf (R.frame_matches fun _ => R.digit_lt hf)
    (fun _ hw hi => inputs_ok h (fun _ hd _ hi => value_ok (h.shift hd) hi) hw hi) hi

/-! ## Finite target family -/

private def idOf (R : Rules) (k a : Nat) (f g : Nat → Nat) :=
  R.pairAt a f g + R.pairSize * encode R (k+1) a

private theorem id_lt (R : Rules) (k a : Nat) (f g : Nat → Nat) :
    idOf R k a f g < Probe.familyBase R ^ ((k+2)^R.D.length) := by
  apply Nat.lt_of_lt_of_le (pair_lt (R.pairAt_lt a f g) (encode_lt R (k+1) a))
  rw [Probe.familyBase,Nat.mul_pow]
  apply Nat.mul_le_mul_right
  exact Nat.le_self_pow (by have := Nat.pow_pos (n := R.D.length) (by omega : 0 < k+2);omega) _

/-- Decode a proposed stream of memory pairs. -/
def path (R : Rules) (k x i : Nat) :=
  let z := x/R.pairSize
  let pair := x%R.pairSize
  R.pairAt i (play R k z (R.lowerMemory pair))
    (play R k z (R.lowerMemory (pair/R.memories)))

private theorem path_ok (hf : R.Legal a f) (hg : R.Legal a g) (hw : R.w ≤ 2^k)
    (hi : i < 2^k) : path R k (idOf R k a f g) i = R.pairAt (a+i) f g := by
  have frame {f} (hf : R.Legal a f) :
      R.frame i (play R k (encode R (k+1) a) (R.frame a f)) = R.frame (a+i) f := by
    apply R.encode_eq
    intro j hj
    rw [Nat.add_assoc a i j]
    exact play_ok hf (by rw [Nat.pow_succ];omega)
  have right : R.lowerMemory (R.pairAt a f g/R.memories) = R.frame a g := by
    rw [pairAt,Nat.add_mul_div_left _ _ R.memory_pos,
      Nat.div_eq_of_lt (R.frame a f).isLt,Nat.zero_add]
    exact Fin.ext (Nat.mod_eq_of_lt (R.frame a g).isLt)
  unfold path idOf
  rw [Nat.add_mul_div_left _ _ R.pairSize_pos,Nat.div_eq_of_lt (R.pairAt_lt _ _ _),
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (R.pairAt_lt _ _ _)]
  dsimp only
  rw [right,lowerMemory_pair,pairAt,pairAt,frame hf,frame hg]

def coefficient (R : Rules) := Probe.familyBase R * Probe.familyBase R

def capacity (R : Rules) (k : Nat) := coefficient R ^ ((k+2)^R.D.length)

/-- Each index supplies two candidate memories and a digit at every offset.
Enumeration can include rows that never arise in real play. -/
def candidate (R : Rules) (k x i : Nat) :=
  let count := Probe.familyBase R ^ ((k+2)^R.D.length)
  path R k (x%count) i +
    R.pairSize * R.atDigit (R.lowerMemory (path R k (x/count) i)) 0

theorem candidate_lt (R : Rules) (k x i : Nat) : candidate R k x i < R.testSize :=
  pair_lt (show path R k (x%(Probe.familyBase R ^ ((k+2)^R.D.length))) i < R.pairSize
    from R.pairAt_lt _ _ _) (R.atDigit_lt _ _)

theorem covers (hw : R.w ≤ 2^k) (hf : R.Legal a f) (hg : R.Legal a g)
    {p : Nat → Nat} (hp : R.Legal b p) :
    ∃ x < capacity R k, ∀ i < 2^k,
      candidate R k x i = R.pairAt (a+i) f g + R.pairSize * p (b+i) := by
  let count := Probe.familyBase R ^ ((k+2)^R.D.length)
  let x := idOf R k a f g
  let y := idOf R k b p p
  have hx : x < count := id_lt _ _ _ _ _
  have hy : y < count := id_lt _ _ _ _ _
  have pos : 0 < count := by omega
  refine ⟨x+count*y,by rw [capacity,coefficient,Nat.mul_pow];exact pair_lt hx hy,?_⟩
  intro i hi
  have he : R.atDigit (R.frame (b+i) p) 0 = p (b+i) :=
    R.frame_matches (fun _ => R.digit_lt (hp.later (Nat.le_add_right b i))) 0 R.positive
  change path R k ((x+count*y)%count) i + R.pairSize *
    R.atDigit (R.lowerMemory (path R k ((x+count*y)/count) i)) 0 = _
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.add_mul_div_left _ _ pos,
    Nat.div_eq_of_lt hx,Nat.zero_add]
  unfold x y
  rw [path_ok hf hg hw hi,path_ok hp hp hw hi,lowerMemory_pair,he]

end IMark.Driven.Rules.ProbeDecoder
