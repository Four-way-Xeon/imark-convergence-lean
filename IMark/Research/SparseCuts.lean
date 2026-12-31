import IMark.Research.ResetWord

/-!
# How a newly possible disagreement depends on its starting bits

An observation at a fixed heap is a Boolean function of the initial
history. The small tables below certify closure of those functions
under prepending either possible blocking bit.

A trace whose last seed bit is false can always be extended one step
backwards, by assigning true to the preceding bit. Thus, if there was
agreement from the preceding start, every even history agrees with
true play at the target. Only five nonconstant partitions remain for
{1,4} and only one for {2,3}.
-/

namespace IMark.Long.Sparse

open Rank

variable {u v a b k c m s : Nat} {B p q : Nat → Bool}

private def cuts (u : Nat) : List Nat :=
  if u = 1 then
    [0,17,68,85,1280,1285,2570,3850,3855,12320,12336,12337,12405,13090,
     13107,13175,16448,16452,16469,17476,17493,17732,17733,17749,20302,20303,
     20560,20565,21845,24415,28784,28789,30069,30583,34952,35466,36746,36751,
     41120,43690,44970,44975,45232,45233,47786,47802,47803,48042,48059,49066,
     49083,49087,52360,52428,52445,53130,53198,53199,53215,61680,61685,62965,
     64250,64255,65450,65467,65518,65535]
  else [0,3,17,19,84,85,170,171,236,238,252,255]

/-- Bit j of a selector says whether initial history j gives the
opposite answer to the true sequence. In j the units bit is the last seed. -/
def selectors (u : Nat) : List Nat :=
  if u = 1 then [0xAAAA,0x8888,0xA0A0,0x0A0A,0x8A8A] else [0xAA]

private def base (v : Nat) : Nat := (2^(2^v)-1)*2/3

private def pull (u v : Nat) (d : Bool) (c t : Nat) : Bool :=
  (List.range (2^v)).all fun i => t.testBit i == c.testBit (step u v d i)

private def constantEven (v c : Nat) : Bool :=
  (List.range (2^v)).all fun i => i.testBit 0 || c.testBit i == c.testBit 0

private def verifyCuts (u v : Nat) : Bool :=
  let t := cuts u
  t.contains (base v) &&
    (List.range (2^v)).all (fun i => (base v).testBit i == i.testBit 0) &&
    t.all fun c =>
      (t.any (pull u v false c)) && (t.any (pull u v true c)) &&
      (!constantEven v c || (0 :: selectors u).any fun s =>
        (List.range (2^v)).all fun i =>
          (c.testBit i != c.testBit 0) == s.testBit i)

set_option maxHeartbeats 4000000 in
private theorem verifiedCuts (g : Star u v) : verifyCuts u v = true := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem observation (g : Star u v) (hm : a+(v-1)+k = m) :
    ∃ c ∈ cuts u, ∀ p, Tracks u v a B p → c.testBit (frame u p a) = p m := by
  have h := verifiedCuts g
  simp only [verifyCuts, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
    beq_iff_eq, List.any_eq_true] at h
  induction k generalizing a with
  | zero =>
    refine ⟨base v,h.1.1,?_⟩
    intro p hp
    rw [h.1.2 _ (List.mem_range.mpr (frame_lt g _ _)), frame_last g]
    exact congrArg p (by omega)
  | succ k ih =>
    obtain ⟨c,hc,hp⟩ := ih (a := a+1) (by omega)
    obtain ⟨t,ht,he⟩ : ∃ t ∈ cuts u, pull u v (B (a+v)) c t = true := by
      cases B (a+v)
      · exact (h.2 c hc).1.1
      · exact (h.2 c hc).1.2
    refine ⟨t,ht,?_⟩
    intro p hs
    have e := beq_iff_eq.mp (List.all_eq_true.mp he _
      (List.mem_range.mpr (frame_lt g p a)))
    rw [e, ← hs.slide g (Nat.le_refl a)]
    exact hp p (hs.restrict (Nat.le_succ _))

/-- Prepending a suitable bit makes the last seed a legal update. -/
private theorem prepend (g : Star u v) (ha : 0 < a) (hp : Tracks u v a B p)
    (h : p (a+(v-1)) = true → B (a+(v-1)) = false ∧ p (a+(v-1)-u) = false) :
    ∃ q, Tracks u v (a-1) B q ∧ Same q p a := by
  let q := fun n => if n = a-1 then !p (a+(v-1)) else p n
  have hg := g.pos
  have he : Same q p a := by
    intro i hi
    exact ite_eq_right (by omega)
  refine ⟨q,?_,he⟩
  intro i hi
  by_cases hl : a+v ≤ i
  · rw [he i (by omega), he (i-u) (by omega), he (i-v) (by omega), hp i hl]
  rw [show i = a+(v-1) by omega, he _ (by omega), he (a+(v-1)-u) (by omega),
    show a+(v-1)-v = a-1 by omega, show q (a-1) = !p (a+(v-1)) from ite_eq_left rfl]
  cases e : p (a+(v-1))
  · simp
  · simp [(h e).1,(h e).2]

theorem inherited (g : Star u v) (ha : 0 < a) (hm : a ≤ m)
    (h₀ : Agree u v B (a-1) m) (hq : Tracks u v (a-1) B q)
    (hp : Tracks u v a B p)
    (h : p (a+(v-1)) = true → B (a+(v-1)) = false ∧ p (a+(v-1)-u) = false) :
    p m = q m := by
  obtain ⟨t,ht,he⟩ := prepend g ha hp h
  exact (he m hm).symm.trans (h₀ t q ht hq m (Nat.le_refl _))

/-- Each nonconstant observation that was constant one start earlier
belongs to one of the listed partitions. This applies to any blocking word. -/
theorem selector (g : Star u v) (ha : 0 < a) (hm : a+(v-1) ≤ m)
    (h₀ : Agree u v B (a-1) m) (hq : Tracks u v (a-1) B q) :
    ∃ s ∈ 0 :: selectors u, ∀ p, Tracks u v a B p →
      (p m ≠ q m ↔ s.testBit (frame u p a) = true) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨c,hc,hp⟩ := observation (B := B) g hk.symm
  have equiv (i) (hi : i < 2^v) (he : i.testBit 0 = false) : c.testBit i = q m := by
    let p := fromBits u v a B i
    have ht : Tracks u v a B p := fromBits_tracks g _ _ _
    have hf : frame u p a = i := fromBits_frame g hi
    rw [← hf, hp p ht]
    apply inherited g ha (by omega) h₀ hq ht
    rw [← frame_last g p a, hf, he]
    simp
  have e₀ := equiv 0 (Nat.two_pow_pos v) rfl
  have h := verifiedCuts g
  simp only [verifyCuts, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  have heven : constantEven v c = true := by
    rw [constantEven, List.all_eq_true]
    intro i hi
    cases e : i.testBit 0
    · simp [equiv i (List.mem_range.mp hi) e,e₀]
    · simp
  obtain ⟨s,hs,he⟩ := (h.2 c hc).2.resolve_left (by simp [heven])
  refine ⟨s,hs,?_⟩
  intro p ht
  have eq := he _ (List.mem_range.mpr (frame_lt g p a))
  rw [hp _ ht, e₀] at eq
  rw [← eq, bne_iff_ne]
private theorem adjacent_zero {k : Nat} (h : value 1 4 k = 0) :
    value 1 4 (k+1) ≠ 0 := by
  rw [value_eq,ne_eq,mex_eq_zero_iff]
  intro ne
  apply ne
  refine List.mem_map.mpr ⟨k,?_,h⟩
  simp only [moves,IMark.moves]
  split <;> simp

/-- Once positions a+3 and a+8 are both blocked, neither a+6 nor
a+10 can be blocked. In either case the two even positions would need
consecutive zeros at their half-size positions. -/
private theorem obstruction
    (h₀ : block 1 4 0 (a+3) = true) (h₄ : block 1 4 0 (a+8) = true) :
    block 1 4 0 (a+6) = false ∧ block 1 4 0 (a+10) = false := by
  have div (n : Nat) (h : block 1 4 0 n = true) :
      (2 ∣ n ∧ value 1 4 (n/2) = 0) ∨ (3 ∣ n ∧ value 1 4 (n/3) = 0) := by
    rw [block, decide_eq_true_eq] at h
    simp only [divValues, List.mem_map, mem_divisions,
      List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h|⟨t,⟨d,hd,_,_,hdv,rfl⟩,he⟩
    · omega
    rcases hd with rfl|rfl
    · exact Or.inl ⟨hdv,he⟩
    · exact Or.inr ⟨hdv,he⟩
  have g₀ := div _ h₀
  have g₄ := div _ h₄
  constructor
  · cases e : block 1 4 0 (a+6)
    · rfl
    have g₂ := div _ e
    have n₃ := adjacent_zero (k := (a+3)/3) (by omega)
    rw [show (a+3)/3+1 = (a+6)/3 by omega] at n₃
    have n₂ := adjacent_zero (k := (a+6)/2) (by omega)
    rw [show (a+6)/2+1 = (a+8)/2 by omega] at n₂
    omega
  · cases e : block 1 4 0 (a+10)
    · rfl
    have g₆ := div _ e
    have n₂ := adjacent_zero (k := (a+8)/2) (by omega)
    rw [show (a+8)/2+1 = (a+10)/2 by omega] at n₂
    omega

private theorem collide {i j : Nat} (g : Star u v) (hm : a+k ≤ m)
    (hi : i < 2^v) (hj : j < 2^v)
    (h : ∀ p, Tracks u v a B p → (p m ≠ q m ↔ s.testBit (frame u p a) = true))
    (e : feed u v i (letters B v a k) = feed u v j (letters B v a k)) :
    s.testBit i = s.testBit j := by
  have hp := fromBits_tracks g B a i
  have ht := fromBits_tracks g B a j
  have hef := fromBits_frame (B := B) (a := a) g hi
  have het := fromBits_frame (B := B) (a := a) g hj
  have eq := h _ hp
  have eq' := h _ ht
  rw [hef] at eq
  rw [het] at eq'
  rw [← hef, ← het, feed_letters g hp, feed_letters g ht] at e
  apply Bool.eq_iff_iff.mpr
  rw [← eq, ← eq', same_of_frame g hp ht (by omega) (Nat.le_refl _) e m hm]

private theorem four : ∀ a b d : Bool,
    feed 1 4 5 [a,b,false,d] = feed 1 4 12 [a,b,false,d] := by decide +kernel

private theorem six : ∀ a b c d f : Bool,
    feed 1 4 3 [a,b,c,d,false,f] = feed 1 4 7 [a,b,c,d,false,f] := by decide +kernel

private theorem eight : ∀ a b c d e f h : Bool,
    feed 1 4 3 [a,b,c,d,e,f,false,h] = feed 1 4 7 [a,b,c,d,e,f,false,h] ∨
    feed 1 4 1 [a,b,c,d,e,f,false,h] = feed 1 4 8 [a,b,c,d,e,f,false,h] := by
  decide +kernel

/-- The two excluded masks would separate histories 3 and 7. First
show that each of those masks also needs the gate on the last seed. -/
private theorem needed (ha : 0 < a) (hm : a+8 ≤ m)
    (h₀ : Agree 1 4 (block 1 4 0) (a-1) m)
    (hq : Tracks 1 4 (a-1) (block 1 4 0) q)
    (h : ∀ p, Tracks 1 4 a (block 1 4 0) p →
      (p m ≠ q m ↔ s.testBit (frame 1 p a) = true))
    (hs : s = 0xA0A0 ∨ s = 0x0A0A) :
    block 1 4 0 (a+3) = true ∧ block 1 4 0 (a+8) = true := by
  have g : Star 1 4 := Or.inl ⟨rfl,rfl⟩
  constructor
  · cases e : block 1 4 0 (a+3)
    · have ne (i : Nat) (hi : i < 16) (h₁ : i.testBit 1 = false) : s.testBit i ≠ true := by
        have ht := fromBits_tracks g (block 1 4 0) a i
        have nh := h _ ht
        rw [fromBits_frame g hi] at nh
        intro hx
        apply nh.mpr hx
        apply inherited g ha (by omega) h₀ hq ht
        intro _
        refine ⟨e,?_⟩
        rw [fromBits, ite_eq_right (by omega), show a+4-1-(a+(4-1)-1) = 1 by omega]
        exact h₁
      rcases hs with rfl|rfl
      · exact False.elim (ne 5 (by decide) (by decide) (by decide))
      · exact False.elim (ne 1 (by decide) (by decide) (by decide))
    · rfl
  · cases e : block 1 4 0 (a+8)
    · have he : feed 1 4 3 (letters (block 1 4 0) 4 a 6) =
          feed 1 4 7 (letters (block 1 4 0) 4 a 6) := by
        simp only [letters, show a+1+1+1+1+4 = a+8 by omega, e]
        exact six _ _ _ _ _
      have bad := collide g (by omega) (by decide) (by decide) h he
      rcases hs with rfl|rfl <;> contradiction
    · rfl

/-- Actual division inputs eliminate two of the five partitions. -/
def remaining (u : Nat) : List Nat :=
  if u = 1 then [0xAAAA,0x8888,0x8A8A] else [0xAA]

theorem eliminate (g : Star u v) (ha : 0 < a) (hm : a+8 ≤ m)
    (h₀ : Agree u v (block u v 0) (a-1) m)
    (hq : Tracks u v (a-1) (block u v 0) q)
    (hs : s ∈ selectors u)
    (h : ∀ p, Tracks u v a (block u v 0) p →
      (p m ≠ q m ↔ s.testBit (frame u p a) = true)) :
    s ∈ remaining u := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have g : Star 1 4 := Or.inl ⟨rfl,rfl⟩
    by_cases hz : s = 0xA0A0 ∨ s = 0x0A0A
    · obtain ⟨hleft,hright⟩ := needed ha hm h₀ hq h hz
      obtain ⟨h₂,h₆⟩ := obstruction hleft hright
      rcases hz with rfl|rfl
      · have he : feed 1 4 5 (letters (block 1 4 0) 4 a 4) =
            feed 1 4 12 (letters (block 1 4 0) 4 a 4) := by
          simp only [letters, show a+1+1+4 = a+6 by omega, h₂]
          exact four _ _ _
        have bad := collide g (by omega) (by decide) (by decide) h he
        exact False.elim ((by decide : (0xA0A0 : Nat).testBit 5 ≠ (0xA0A0 : Nat).testBit 12) bad)
      · have he : feed 1 4 3 (letters (block 1 4 0) 4 a 8) =
            feed 1 4 7 (letters (block 1 4 0) 4 a 8) ∨
            feed 1 4 1 (letters (block 1 4 0) 4 a 8) =
            feed 1 4 8 (letters (block 1 4 0) 4 a 8) := by
          simp only [letters, show a+1+1+1+1+1+1+4 = a+10 by omega, h₆]
          exact eight _ _ _ _ _ _ _
        rcases he with he|he
        · have bad := collide g hm (by decide) (by decide) h he
          exact False.elim ((by decide : (0x0A0A : Nat).testBit 3 ≠ (0x0A0A : Nat).testBit 7) bad)
        · have bad := collide g hm (by decide) (by decide) h he
          exact False.elim ((by decide : (0x0A0A : Nat).testBit 1 ≠ (0x0A0A : Nat).testBit 8) bad)
    simp only [selectors,remaining, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
    omega
  · exact hs

/-- The all-true Boolean history corresponds to guessing value zero at
all v initial positions. -/
def testIndex (_u v _a : Nat) : Nat := 2^v-1

theorem detected (g : Star u v) (ha : 0 < a) (hm : a+8 ≤ m)
    (h₀ : Agree u v (block u v 0) (a-1) m)
    (hq : Tracks u v (a-1) (block u v 0) q)
    (hs : s ∈ selectors u)
    (h : ∀ p, Tracks u v a (block u v 0) p →
      (p m ≠ q m ↔ s.testBit (frame u p a) = true)) :
    s.testBit (testIndex u v a) = true := by
  have h' := eliminate g ha hm h₀ hq hs h
  unfold testIndex
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [remaining] at h'
    rcases h' with rfl|rfl|rfl <;> decide +kernel
  · simp [remaining] at h'
    subst s
    decide +kernel

end IMark.Long.Sparse
