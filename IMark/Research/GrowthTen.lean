import IMark.Research.GrowthBox

/-!
# Two maximal five-windows per vertex

Ten consecutive heaps with four zeros have very few possible masks.
A triangle records a mask and the two masks at its exact quotients.
All three satisfy the same occupancy condition. For an interior triangle
one can complete a commuting square above, to the left and to the right.
Two rounds of imposing this necessary condition leave five triangles,
each forcing twelve full sliding windows by the ordinary recurrence.

All tables are checked in the Lean kernel. No search result about
the actual infinite sequence is assumed.
-/

namespace IMark.Long.GrowthTen

open Density SlidingGrid
open Rank (Star)

variable {u v a b c x y z i j k n : Nat}

def code (u v n : Nat) : Nat → Nat
  | 0 => 0
  | m+1 => mark u v n + 2*code u v (n+1) m

theorem code_lt (u v n k : Nat) : code u v n k < 2^k := by
  induction k generalizing n with
  | zero => simp [code]
  | succ k ih =>
    have := ih (n+1)
    rw [code,Nat.pow_succ]
    unfold mark
    split <;> omega

theorem reads (hi : i < k) : (code u v n k).testBit i = true ↔ value u v (n+i) = 0 := by
  induction k generalizing n i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      rw [code,Nat.testBit_eq_decide_div_mod_eq,Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,
        Nat.add_zero]
      by_cases e : value u v n = 0 <;> simp [mark,e]
    | succ i =>
      rw [Nat.testBit_add_one,code,Nat.add_mul_div_left _ _ (by decide : 0 < 2),
        show mark u v n/2 = 0 by unfold mark; split <;> omega,Nat.zero_add,ih (by omega),
        show n+1+i = n+(i+1) by omega]

def pulse (w i : Nat) : Nat := (w.testBit i).toNat

theorem total_of_read {w : Nat → Bool}
    (same : ∀ i < k, w (a+i) = true ↔ value u v (n+i) = 0) :
    total (fun i => (w i).toNat) a k = count u v n k := by
  induction k generalizing a n with
  | zero => rfl
  | succ k ih =>
    have head : (w a).toNat = mark u v n := by
      have e := same 0 (by omega)
      simp only [Nat.add_zero] at e
      cases h : w a <;> simp_all [mark]
    rw [count,total,total,head]
    congr 1
    apply ih
    intro i hi
    rw [show a+1+i = a+(i+1) by omega,show n+1+i = n+(i+1) by omega]
    exact same _ (by omega)

/-- The ten bits have four ones and no two of them are separated
by an allowed subtraction. -/
def possible (u v w : Nat) : Bool :=
  (total (pulse w) 0 10 == 4) &&
  (List.range 10).all fun i =>
    !(w.testBit i &&
      ((decide (u ≤ i) && w.testBit (i-u)) || (decide (v ≤ i) && w.testBit (i-v))))

def words (u : Nat) : List Nat :=
  if u = 1 then [165,293,297,329,330,585,586,594,645,658,660]
  else [99,195,198,387,390,396,547,561,771,774,780,785,792]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
theorem words_verified (g : Star u v) :
    (List.range 1024).filter (possible u v) = words u := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

abbrev Triangle := Nat × Nat × Nat

/-- Test the ten recurrence positions. A boundary heap may have
unrecorded subtraction options, so at i < v only exclusion is used. -/
def compatible (u v : Nat) (t : Triangle) : Bool :=
  (List.range 10).all fun i =>
    let blocked := (decide (u ≤ i) && t.1.testBit (i-u)) ||
      (decide (v ≤ i) && t.1.testBit (i-v)) ||
      (decide (2 ∣ i) && t.2.1.testBit (i/2)) ||
      (decide (3 ∣ i) && t.2.2.testBit (i/3))
    if blocked then !t.1.testBit i else decide (i < v) || t.1.testBit i

def triangles (u v : Nat) : List Triangle :=
  (words u).flatMap fun a =>
    (words u).flatMap fun b =>
      ((words u).map fun c => (a,b,c)).filter (compatible u v)

def square (t p q : Triangle) :=
  t.2.1 == p.1 && t.2.2 == q.1 && p.2.2 == q.2.1

/-- Check separately for a square in each of three possible roles. -/
def interior (l : List Triangle) (t : Triangle) :=
  (l.any fun p => t.2.1 == p.1 && l.any fun q => square t p q) &&
  (l.any fun p => p.2.1 == t.1 && l.any fun q => square p t q) &&
  (l.any fun p => p.2.2 == t.1 && l.any fun q => square p q t)

def prune (l : List Triangle) := l.filter (interior l)

def stage (u : Nat) : List Triangle :=
  if u = 1 then
    [ (165,660,330),
      (297,330,660),
      (330,165,297),
      (594,594,594),
      (594,594,658),
      (594,658,594),
      (594,658,658),
      (660,297,165) ]
  else
    [ (99,198,792),
      (99,390,792),
      (198,561,99),
      (198,561,547),
      (390,396,396),
      (390,396,547),
      (390,396,561),
      (396,396,396),
      (396,396,561),
      (561,792,198),
      (792,99,561) ]

def finalSet (u : Nat) : List Triangle :=
  if u = 1 then
    [ (165,660,330),
      (297,330,660),
      (330,165,297),
      (594,594,594),
      (660,297,165) ]
  else
    [ (99,198,792),
      (198,561,99),
      (396,396,396),
      (561,792,198),
      (792,99,561) ]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000 in
theorem first (g : Star u v) : prune (triangles u v) = stage u := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

set_option maxHeartbeats 2000000 in
theorem second (g : Star u v) : prune (stage u) = finalSet u := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

def predict (t : Triangle) (i : Nat) := t.1.testBit (i%5)

def fills (u v : Nat) (t : Triangle) : Bool :=
  ((List.range 16).all fun i =>
    if i < 10 then predict t i == t.1.testBit i else
      predict t i == !(predict t (i-u) || predict t (i-v) ||
        (decide (2 ∣ i) && t.2.1.testBit (i/2)) ||
        (decide (3 ∣ i) && t.2.2.testBit (i/3)))) &&
  (List.range 12).all fun i => total (fun z => (predict t z).toNat) i 5 == 2

set_option maxHeartbeats 2000000 in
theorem final_verified (g : Star u v) : (finalSet u).all (fills u v) = true := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

open Tracks

theorem word_mem (g : Star u v) (h : count u v n 10 = 4) :
    code u v n 10 ∈ words u := by
  rw [← words_verified g,List.mem_filter,List.mem_range]
  refine ⟨code_lt _ _ _ _,?_⟩
  rw [possible,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rw [← h]
    exact total_of_read (w := (code u v n 10).testBit) fun i hi => by
      rw [Nat.zero_add,reads hi]
  apply List.all_eq_true.mpr
  intro i hi
  have lim := List.mem_range.mp hi
  rw [Bool.not_eq_true',Bool.eq_false_iff]
  intro bad
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,reads lim,
    reads (show i-u < 10 by omega),reads (show i-v < 10 by omega)] at bad
  obtain ⟨hz,(⟨lo,hit⟩|⟨lo,hit⟩)⟩ := bad
  · apply sub_u_ne g.pos.1 (by omega) hz
    rwa [Nat.add_sub_assoc lo]
  · apply sub_v_ne (Nat.lt_trans g.pos.1 g.pos.2) (by omega) hz
    rwa [Nat.add_sub_assoc lo]

def triangle (u v n : Nat) : Triangle :=
  (code u v n 10, code u v (n/2) 10, code u v (n/3) 10)

private theorem gate (hd : 6 ∣ n) (hn : 6 ≤ n) :
    0 ∈ divValues u v (n+i) ↔
      (2 ∣ i ∧ value u v (n/2+i/2) = 0) ∨
      (3 ∣ i ∧ value u v (n/3+i/3) = 0) := by
  constructor
  · intro e
    rcases gate_cases e with ⟨d,z⟩|⟨d,z⟩
    · exact .inl ⟨by omega,by rwa [show n/2+i/2 = (n+i)/2 by omega]⟩
    · exact .inr ⟨by omega,by rwa [show n/3+i/3 = (n+i)/3 by omega]⟩
  · rintro (⟨d,z⟩|⟨d,z⟩)
    · exact List.mem_map.mpr ⟨n/2+i/2,mem_divisions.mpr
        ⟨2,by simp,by decide,by omega,by omega,by omega⟩,z⟩
    · exact List.mem_map.mpr ⟨n/3+i/3,mem_divisions.mpr
        ⟨3,by simp,by decide,by omega,by omega,by omega⟩,z⟩

private theorem branch {p : Prop} [Decidable p] {x y : Bool} (yes : p → x = true)
    (no : ¬p → y = true) : (if p then x else y) = true := by
  split
  · apply yes; assumption
  · apply no; assumption

theorem compatible_of_aligned (g : Star u v) (hd : 6 ∣ n) (hn : 6 ≤ n) :
    compatible u v (triangle u v n) = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have lim := List.mem_range.mp hi
  have hv : v ≤ 4 := by unfold Star at g; omega
  have real := real_zero_iff (u := u) (v := v) g.pos.1 g.pos.2
    (m := n+i) (by omega)
  rw [gate hd hn] at real
  simp only [triangle]
  apply branch
  · intro h
    rw [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,reads lim,real]
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      reads (show i-u < 10 by omega),reads (show i-v < 10 by omega),
      reads (show i/2 < 10 by omega),reads (show i/3 < 10 by omega)] at h
    rintro ⟨no₁,no₂,no₃⟩
    rcases h with ((⟨lo,z⟩|⟨lo,z⟩)|h)|h
    · exact no₂ (by rwa [Nat.add_sub_assoc lo])
    · exact no₁ (by rwa [Nat.add_sub_assoc lo])
    · exact no₃ (.inl h)
    · exact no₃ (.inr h)
  · intro h
    rw [Bool.or_eq_true,decide_eq_true_eq,reads lim,real]
    by_cases small : i < v
    · exact .inl small
    have l : u ≤ i := Nat.le_trans (Nat.le_of_lt g.pos.2) (by omega)
    have r : v ≤ i := by omega
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
      reads (show i-u < 10 by omega),reads (show i-v < 10 by omega),
      reads (show i/2 < 10 by omega),reads (show i/3 < 10 by omega)] at h
    rw [Nat.add_sub_assoc l,Nat.add_sub_assoc r]
    exact .inr ⟨fun z => h (.inl (.inl (.inr ⟨r,z⟩))),fun z => h (.inl (.inl (.inl ⟨l,z⟩))),
      fun e => e.elim (fun z => h (.inl (.inr z))) (fun z => h (.inr z))⟩

theorem triangle_mem (g : Star u v) (hd : 6 ∣ n) (hn : 6 ≤ n)
    (top : count u v n 10 = 4) (two : count u v (n/2) 10 = 4)
    (three : count u v (n/3) 10 = 4) : triangle u v n ∈ triangles u v :=
  List.mem_flatMap.mpr ⟨_,word_mem g top,List.mem_flatMap.mpr ⟨_,word_mem g two,
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,word_mem g three,rfl⟩,
      compatible_of_aligned g hd hn⟩⟩⟩

theorem full_of_final (g : Star u v) (hd : 6 ∣ n) (hn : 6 ≤ n)
    (mem : triangle u v n ∈ finalSet u) : Full u v n := by
  have verified := List.all_eq_true.mp (final_verified g) _ mem
  simp only [fills,Bool.and_eq_true,List.all_eq_true,List.mem_range] at verified
  have pred (i : Nat) (hi : i < 16) :
      predict (triangle u v n) i = true ↔ value u v (n+i) = 0 := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have e := verified.1 i hi
      by_cases small : i < 10
      · rw [ite_eq_left small,beq_iff_eq] at e
        rw [e]
        exact reads small
      rw [ite_eq_right small,beq_iff_eq] at e
      have bounds : 0 < u ∧ u < v ∧ v ≤ i := by unfold Star at g; omega
      rw [e,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
        real_zero_iff g.pos.1 g.pos.2 (by omega),gate hd hn]
      simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,triangle,
        reads (show i/2 < 10 by omega),reads (show i/3 < 10 by omega)]
      have ih₁ := ih (i-u) (by omega) (by omega)
      have ih₂ := ih (i-v) (by omega) (by omega)
      rw [Nat.add_sub_assoc (show u ≤ i by omega),Nat.add_sub_assoc (show v ≤ i by omega)]
      simp only [triangle] at ih₁ ih₂
      rw [ih₁,ih₂]
      grind only
  intro i hi
  have fills := beq_iff_eq.mp (verified.2 i hi)
  change count u v (n+i) 5 = 2
  rw [← fills]
  exact (total_of_read (w := predict (triangle u v n)) fun t ht => by
    rw [pred _ (by omega),Nat.add_assoc]).symm

end IMark.Long.GrowthTen
