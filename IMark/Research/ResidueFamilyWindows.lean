import IMark.Research.ResidueFamilyLocal
import IMark.LongGenerate

/-!
# A fixed 17-heap test for the second starred row

This file connects the bound on the span of one compressed triple to
arbitrary intervals in both low layers. Every word that resets the phase
contains a resetting subword on at most 17 consecutive heaps. There is a
real 17-heap example where no proper subinterval resets it.

Consequently, the full game has a finite uniform bound if and only if the
starts of successful 17-heap tests have bounded gaps in both low layers.
This is a local characterization. It does not settle whether those gaps
are bounded.
-/

namespace IMark.Long.Triples

open Rank

variable {B : Nat → Bool} {m i n a b L k j : Nat} {r x y : Tag} {w : List Tag}

private theorem add_head (r : Tag) (w : List Tag) : (add r w).head? = some r := by
  rw [add]
  split
  · assumption
  · rfl

private theorem extend (hi : i ≤ m+L) :
    letters B i (m+(L+1)-i) =
      if B (m+L) then add (tag (m+L)) (letters B i (m+L-i))
      else letters B i (m+L-i) := by
  rw [show m+(L+1)-i = m+L-i+1 by omega, letters, Nat.add_sub_of_le hi]

/-- Represent the last letter by the last blocked heap. -/
private theorem last (he : letters B m L = x :: w) :
    ∃ i, m ≤ i ∧ i < m+L ∧ B i = true ∧ tag i = x ∧
      letters B i (m+L-i) = [x] ∧ ∀ t, i < t → t < m+L → B t = false := by
  induction L with
  | zero => simp [letters] at he
  | succ L ih =>
    by_cases hb : B (m+L) = true
    · simp only [letters, hb, ↓reduceIte] at he
      have hs := add_head (tag (m+L)) (letters B m L)
      rw [he, List.head?_cons, Option.some.injEq] at hs
      subst x
      refine ⟨m+L, by omega, by omega, hb, rfl, ?_, by intros; omega⟩
      rw [show m+(L+1)-(m+L) = 1 by omega]
      simp [letters, add, hb]
    · simp only [letters, ite_eq_right hb] at he
      obtain ⟨i,hi,hl,ht,hr,hw,hn⟩ := ih he
      refine ⟨i,hi,by omega,ht,hr,?_,?_⟩
      · rw [extend (by omega : i ≤ m+L), ite_eq_right hb, hw]
      · intro t htt htl
        by_cases heq : t = m+L
        · subst t; exact Bool.not_eq_true _ |>.mp hb
        exact hn t htt (by omega)

/-- For the last two distinct letters, start at the last occurrence of
the older one. All intervening blocks then have the newer letter. -/
private theorem last_two (he : letters B m L = y :: x :: w) :
    ∃ i, m ≤ i ∧ i < m+L ∧ B i = true ∧ tag i = x ∧
      letters B i (m+L-i) = [y,x] ∧
      (∃ t, i < t ∧ t < m+L ∧ B t = true) ∧
      ∀ t, i < t → t < m+L → B t = true → tag t = y := by
  induction L with
  | zero => simp [letters] at he
  | succ L ih =>
    by_cases hb : B (m+L) = true
    · simp only [letters, hb, ↓reduceIte, add] at he
      split at he
      · rename_i hh
        rw [he, List.head?_cons, Option.some.injEq] at hh
        obtain ⟨i,hi,hl,ht,hr,hw,⟨p,hp,hp',hbt⟩,hn⟩ := ih he
        refine ⟨i,hi,by omega,ht,hr,?_,⟨p,hp,by omega,hbt⟩,?_⟩
        · rw [extend (by omega : i ≤ m+L), ite_eq_left hb, hw, ← hh]
          simp [add]
        · intro t htt htl hbt
          by_cases heq : t = m+L
          · exact heq.symm ▸ hh.symm
          exact hn t htt (by omega) hbt
      · rename_i hh
        obtain ⟨hr,hw⟩ := List.cons.inj he
        simp only [hw, List.head?_cons, Option.some.injEq] at hh
        obtain ⟨i,hi,hl,ht,hx,hw',hn⟩ := last hw
        refine ⟨i,hi,by omega,ht,hx,?_,⟨m+L,hl,by omega,hb⟩,?_⟩
        · rw [extend (by omega : i ≤ m+L), ite_eq_left hb, hw', add,
            ite_eq_right (by simpa using hh), hr]
        · intro t htt htl hbt
          by_cases heq : t = m+L
          · exact heq.symm ▸ hr
          have := hn t htt (by omega)
          simp_all
    · simp only [letters, ite_eq_right hb] at he
      obtain ⟨i,hi,hl,ht,hr,hw,⟨p,hp,hp',hbt⟩,hn⟩ := ih he
      refine ⟨i,hi,by omega,ht,hr,?_,⟨p,hp,by omega,hbt⟩,?_⟩
      · rw [extend (by omega : i ≤ m+L), ite_eq_right hb, hw]
      · intro t htt htl hbt
        by_cases heq : t = m+L
        · subst t; contradiction
        exact hn t htt (by omega) hbt

private theorem added (h : Hit (add r w)) :
    Hit w ∨ ∃ y x t, w = y :: x :: t ∧ y ≠ r ∧ resets x y r := by
  unfold add at h
  split at h
  · exact .inl h
  · rename_i he
    match w with
    | [] => exact False.elim h
    | [_] => exact False.elim h
    | y::x::t =>
      rcases h with h | h
      · exact .inr ⟨y,x,t,rfl,by simpa using he,h⟩
      · exact .inl h

/-- The first and last blocks are separated by `k` heaps. A block occurs
strictly between them, and all such blocks have the middle residue. -/
def Shape (j a k : Nat) (y : Tag) : Prop :=
  Narrow j a k (diff (tag a) y) ∧ resets (tag a) y (tag (a+k)) ∧
    (∃ t, 0 < t ∧ t < k ∧ block 2 3 j (a+t) = true) ∧
    Hit (letters (block 2 3 j) a (k+1))

theorem extract (h : Hit (letters (block 2 3 j) m L)) :
    ∃ a k y, m ≤ a ∧ a+k+1 ≤ m+L ∧ Shape j a k y := by
  induction L with
  | zero => exact False.elim h
  | succ L ih =>
    have earlier (he : Hit (letters (block 2 3 j) m L)) :
        ∃ a k y, m ≤ a ∧ a+k+1 ≤ m+(L+1) ∧ Shape j a k y := by
      obtain ⟨a,k,y,ha,hl,hw⟩ := ih he
      exact ⟨a,k,y,ha,by omega,hw⟩
    simp only [letters] at h
    split at h
    · rename_i hb
      rcases added h with he | ⟨y,x,t,he,hy,hr⟩
      · exact earlier he
      obtain ⟨i,hi,hl,ht,hx,hw,⟨p,hp,hp',hbt⟩,hn⟩ := last_two he
      subst x
      have ng : Narrow j i (m+L-i) (diff (tag i) y) := by
        refine ⟨ht, by rw [Nat.add_sub_of_le (by omega : i ≤ m+L)]; exact hb, ?_⟩
        intro u hu htop hbt
        have heq := hn (i+u) (by omega) (by omega) hbt
        rw [← heq]
        simp only [diff, tag]
        omega
      refine ⟨i,m+L-i,y,hi,by omega,ng,?_,⟨p-i,by omega,by omega,?_⟩,?_⟩
      · rw [Nat.add_sub_of_le (by omega : i ≤ m+L)]
        exact hr
      · rwa [Nat.add_sub_of_le (by omega : i ≤ p)]
      rw [show m+L-i+1 = m+(L+1)-i by omega, extend (by omega : i ≤ m+L),
        ite_eq_left hb, hw, add,
        ite_eq_right (by simpa using hy)]
      exact .inl hr
    · exact earlier h

/-- A successful interval contains a successful interval of at most
17 heaps, even if it compresses a very long word. -/
theorem short_hit (hj : j < 2) (h : Hit (letters (block 2 3 j) m L)) :
    ∃ a k, m ≤ a ∧ a+k ≤ m+L ∧ k ≤ 17 ∧ Hit (letters (block 2 3 j) a k) := by
  obtain ⟨a,k,_,ha,hl,hg,hr,_,ht⟩ := extract h
  have := narrow_bound hj hg hr
  exact ⟨a,k+1,ha,by omega,by omega,ht⟩

private theorem next_run (B : Nat → Bool) (m L : Nat) (t : Tag) :
    run (letters B m (L+1)) t =
      if B (m+L) then push (tag (m+L)) (run (letters B m L) t)
      else run (letters B m L) t := by
  simp only [letters]
  split
  · exact run_add _ _ _
  · rfl

private theorem compose (B : Nat → Bool) (m k L : Nat) (t : Tag) :
    run (letters B m (k+L)) t =
      run (letters B (m+k) L) (run (letters B m k) t) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [← Nat.add_assoc, next_run, next_run B (m+k) L, ih, Nat.add_assoc m k L]

/-- Resetting is preserved by extending either end of the interval. -/
theorem hit_mono (h : Hit (letters B a k)) (hl : m ≤ a) (hr : a+k ≤ m+L) :
    Hit (letters B m L) := by
  have hf := (flat_iff_hit (letters_reduced _ _ _)).mpr h
  apply (flat_iff_hit (letters_reduced _ _ _)).mp
  intro x y
  rw [show L = (a-m+k)+(m+L-(a+k)) by omega, compose, compose B m (a-m+k) _ y,
    compose B m (a-m) k x, compose B m (a-m) k y, Nat.add_sub_of_le hl, hf _ (run _ y)]

/-- A test on an interval of a fixed size, measured in heaps. -/
def Test (j m : Nat) := Hit (letters (block 2 3 j) m 17)

/-- Successful tests begin within `K` heaps of every possible first
update, in both low layers. -/
def BoundedGaps (K : Nat) : Prop :=
  ∀ j, j < 2 → ∀ a, ∃ m, a+3 ≤ m ∧ m ≤ a+3+K ∧ Test j m

theorem windows_necessary (h : PaperBound 2 3 k) : BoundedGaps (6+k) := by
  intro j hj a
  obtain ⟨m,n,hm,hl,hn,ht⟩ := short_hit hj (necessary h j hj a)
  exact ⟨m,hm,by omega,hit_mono ht (by omega) (by omega)⟩

theorem windows_sufficient (h : BoundedGaps k) : PaperBound 2 3 (2*k+113) := by
  have hh : Both (k+17) := by
    intro j hj a
    obtain ⟨m,hm,hl,ht⟩ := h j hj a
    exact hit_mono ht hm (by omega)
  rw [show 2*k+113 = 2*(k+17)+79 by omega]
  exact sufficient hh

theorem paperBound_iff_windows :
    (∃ c, PaperBound 2 3 c) ↔ ∃ K, BoundedGaps K := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨_,windows_necessary h⟩
  · rintro ⟨_,h⟩
    exact ⟨_,windows_sufficient h⟩

/-! ## A tight real window -/

open IMark.Blocks

/-- A candidate prefix generated by the earlier bit-plane machinery.
Its validity is checked independently by the kernel. -/
private def sample := witness% 2 3 from 24204 length 17
private def plane (i : Nat) := sample.1[i]?.getD 0

private theorem checked : prefixOK 2 3 1 plane = true := by decide +kernel

/-- A short prefix of the actual level-zero blocking sequence. -/
def prefixBlock (m : Nat) := (read (divide plane) 0).testBit m

theorem prefixBlock_eq (hm : m < width) : prefixBlock m = block 2 3 0 m := by
  apply Bool.eq_iff_iff.mpr
  have he := read_divisions (a := 0) (by decide) (by decide) (by decide) checked
    hm (by omega)
  simpa [prefixBlock, block] using he

private def sampleBlock (m : Nat) := (read (divide plane) 24204).testBit (m-24204)

private theorem sample_eq (h : 24204 ≤ m) (hl : m < 24221) :
    sampleBlock m = block 2 3 0 m := by
  apply Bool.eq_iff_iff.mpr
  have he := read_divisions (a := 24204) (by decide) (by decide) (by decide) checked
    (by unfold width; omega : m-24204 < width) (by unfold width; omega)
  rw [Nat.add_sub_of_le h] at he
  simpa [sampleBlock, block] using he

private theorem letters_agree {P Q : Nat → Bool}
    (h : ∀ i, m ≤ i → i < m+L → P i = Q i) : letters P m L = letters Q m L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [letters]
    rw [ih (fun i hi hi' => h i hi (by omega)), h (m+L) (by omega) (by omega)]

private theorem sample_letters (h : 24204 ≤ m) (hl : m+L ≤ 24221) :
    letters (block 2 3 0) m L = letters sampleBlock m L :=
  letters_agree (fun i hi hi' => (sample_eq (by omega : 24204 ≤ i) (by omega)).symm)

/-- The four blocked heaps are 24204, 24208, 24218 and 24220. After
compression the chronological residues are 4,3,0. Both 16-heap
subintervals have only two distinct consecutive letters. -/
theorem example17 :
    letters (block 2 3 0) 24204 17 = [0,3,4] ∧
    letters (block 2 3 0) 24204 16 = [3,4] ∧
    letters (block 2 3 0) 24205 16 = [0,3] := by
  rw [sample_letters (m := 24204) (L := 17) (by decide) (by decide),
    sample_letters (m := 24204) (L := 16) (by decide) (by decide),
    sample_letters (m := 24205) (L := 16) (by decide) (by decide)]
  decide +kernel

/-- Seventeen is the smallest universal length for extracting a reset
from a successful interval in the two low layers. -/
theorem sharp17 :
    Test 0 24204 ∧ ∀ a k, 24204 ≤ a → a+k ≤ 24221 → k < 17 →
      ¬ Hit (letters (block 2 3 0) a k) := by
  constructor
  · unfold Test
    rw [example17.1]
    exact .inl (by decide)
  · intro a k ha hl hk h
    by_cases he : a = 24204
    · have hh := hit_mono (m := 24204) (L := 16) h ha (by omega)
      rw [example17.2.1] at hh
      exact hh
    · have hh := hit_mono (m := 24205) (L := 16) h (by omega) (by omega)
      rw [example17.2.2] at hh
      exact hh

end IMark.Long.Triples
