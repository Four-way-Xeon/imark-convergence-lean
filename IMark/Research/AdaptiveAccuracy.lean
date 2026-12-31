import IMark.Research.SplitCount
import IMark.Research.SparseRange
import IMark.Research.Pointwise

/-!
# Accuracy tests with an individually chosen stopping time

Each legal prediction may choose one prefix of its own. Later starts
use the same genuine division values. A shifted copy of any legal
trajectory is therefore still one of the predictions being tested.
-/

namespace IMark.Long.SplitCount

open Rank Tracks

variable {u v a b A m n N L j : Nat} {f g : Nat → Nat} {cap : Nat → Prop}

def quota (u : Nat) := blockWidth u / 2 + 1

/-- The number of strict improvements needed to beat the maximum
possible credit on a partially read block. -/
def rounds (u : Nat) := quota u * (blockWidth u - quota u) + 1

def Pass (u : Nat) (f g : Nat → Nat) (a m : Nat) : Prop :=
  blockWidth u * errors f g a m < quota u * m

/-- One prefix is enough. The length may depend on both a and f.
The predicate cap restricts the allowed lengths. -/
def Adaptive (u v A : Nat) (cap : Nat → Prop) : Prop :=
  ∀ a, A ≤ a → ∀ f, Legal u v a f → ∃ m, cap m ∧ Pass u f (value u v) a m

def AdaptiveHalf (u v A : Nat) (cap : Nat → Prop) : Prop :=
  ∀ a, A ≤ a → ∀ f, Legal u v a f →
    ∃ m, cap m ∧ 0 < m ∧ 2*errors f (value u v) a m ≤ m

theorem AdaptiveHalf.pass (test : AdaptiveHalf u v A cap) : Adaptive u v A cap := by
  intro a ha f hf
  obtain ⟨m,hm,hp,e⟩ := test a ha f hf
  refine ⟨m,hm,?_⟩
  unfold Pass quota blockWidth
  split <;> omega

private theorem collect (test : Adaptive u v A cap) (h : Star u v)
    (ha : A ≤ a) (hf : Legal u v a f) (j : Nat) :
    ∃ m, blockWidth u * errors f (value u v) a m + j ≤ quota u * m ∧
      ∀ N, (∀ n, cap n → n ≤ N) → m ≤ j*N := by
  induction j with
  | zero =>
    refine ⟨0,?_,by simp⟩
    change blockWidth u * 0 + 0 ≤ quota u * 0
    simp
  | succ j ih =>
    obtain ⟨m,hm,lim⟩ := ih
    obtain ⟨n,hn,e⟩ := test (a+m) (by omega) f (Sparse.legal_later h.pos.1 h.pos.2 hf m)
    refine ⟨m+n,?_,?_⟩
    · unfold Pass at e
      rw [errors_append,Nat.mul_add,Nat.mul_add]
      omega
    intro N bound
    rw [Nat.succ_mul]
    exact Nat.add_le_add (lim N bound) (bound n hn)

/-- Count the full blocks and also the next block, subtracting
at most one error per unread position from the latter estimate. -/
private theorem partial_block {s : Spec} (p : Verified s) (hf : Follows s.u s.v a f)
    (hg : Follows s.u s.v a g) (hb : 108 ≤ b) (align : s.width ∣ b)
    (before : a+s.v ≤ b)
    (bad : ¬ SameFrom f g (b+s.offset+m+s.width)) :
    let q := m / s.width
    q*(s.width/2+1) ≤ errors f g (b+s.offset) m ∧
    (q+1)*(s.width/2+1) + m ≤ errors f g (b+s.offset) m + (q+1)*s.width := by
  let q := m / s.width
  have w := p.1.2.1
  have l : q*s.width ≤ m := Nat.div_mul_le_self _ _
  have r : m < (q+1)*s.width := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ w
  have t : (q+1)*s.width ≤ m+s.width := by rw [Nat.succ_mul];omega
  constructor
  · exact Nat.le_trans (p.many (k := q) hf hg hb align before
      (fun e => bad (e.later (by omega)))) (errors_range (Nat.le_refl _) (by omega))
  have hh := p.many (k := q+1) hf hg hb align before (fun e => bad (e.later (by omega)))
  let d := (q+1)*s.width-m
  have eq := errors_append f g (b+s.offset) m d
  have le := errors_le f g (b+s.offset+m) d
  have hd : m+d = (q+1)*s.width := Nat.add_sub_of_le (by omega)
  rw [hd] at eq
  change (q+1)*(s.width/2+1) + m ≤ errors f g (b+s.offset) m + (q+1)*s.width
  omega

theorem winning_margin (h : Star u v) (hf : Follows u v a f) (hg : Follows u v a g)
    (hb : 108 ≤ b) (align : blockWidth u ∣ b) (before : a+v ≤ b)
    (profit : blockWidth u * errors f g (b+offset u) m + rounds u ≤ quota u * m) :
    SameFrom f g (b+offset u+m+blockWidth u) := by
  apply Classical.byContradiction
  intro bad
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨l,r⟩ := partial_block (m := m) verified14 hf hg hb align before bad
    change 108 * errors f g (b+81) m + 2916 ≤ 55 * m at profit
    simp only [row14] at l r
    omega
  obtain ⟨l,r⟩ := partial_block (m := m) verified23 hf hg hb align before bad
  change 36 * errors f g (b+19) m + 324 ≤ 19 * m at profit
  simp only [row23] at l r
  omega

def allowance (u A N : Nat) := A+108+2*blockWidth u+offset u+rounds u*N

theorem Adaptive.settles (test : Adaptive u v A cap)
    (h : Star u v) (hf : Legal u v a f) :
    ∃ t, SameFrom f (value u v) (a+t) ∧
      ∀ N, (∀ n, cap n → n ≤ N) → t ≤ allowance u A N := by
  let b := nextBase (blockWidth u) a (108+A)
  have w : 0 < blockWidth u := by unfold blockWidth;split <;> decide
  have l : a+(108+A) < b := Nat.lt_mul_div_succ _ w
  have r : b ≤ a+(108+A)+blockWidth u := by
    unfold b nextBase
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have align : blockWidth u ∣ b := Nat.dvd_mul_right _ _
  have le : v ≤ 4 := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hf' : Legal u v (b+offset u) f := by
    have hl := Sparse.legal_later h.pos.1 h.pos.2 hf (b+offset u-a)
    rwa [Nat.add_sub_of_le (by omega : a ≤ b+offset u)] at hl
  obtain ⟨m,e,bound⟩ := collect test h (by omega) hf' (rounds u)
  have late := winning_margin h hf.1 (real_follows h.pos.1 h.pos.2 a)
    (by omega) align (by omega) e
  refine ⟨b+offset u+m+blockWidth u-a,late.later (by omega),?_⟩
  intro N capN
  have := bound N capN
  unfold allowance
  omega

theorem Adaptive.bound (test : Adaptive u v A (fun m => m ≤ N))
    (h : Star u v) : PaperBound u v (deadline u (allowance u A N)) := by
  apply restore h
  intro a
  obtain ⟨t,ht,lim⟩ := test.settles h (guess_zero_legal h a)
  exact ht.later (Nat.add_le_add_left (lim N (fun _ e => e)) a)

private theorem half_of_tail (h : SameFrom f g (a+n)) :
    0 < 2*n+1 ∧ 2*errors f g a (2*n+1) ≤ 2*n+1 := by
  have := h.prefix_bound (n := 2*n+1) (by omega)
  omega

theorem adaptive_of_bound {c : Nat} (h : Star u v) (bound : PaperBound u v c) (A : Nat) :
    AdaptiveHalf u v A (fun m => m ≤ 2*c+1) := by
  intro a _ f hf
  refine ⟨2*c+1,Nat.le_refl _,half_of_tail ?_⟩
  intro i hi
  rw [bound.tail h.pos.1 h.pos.2 hf (real_legal h.pos.1 h.pos.2 a) hi]

theorem pointwise_iff_adaptive (h : Star u v) (A : Nat) :
    Pointwise u v ↔ Adaptive u v A (fun _ => True) := by
  constructor
  · intro good
    apply AdaptiveHalf.pass
    intro a _ f hf
    obtain ⟨t,ht⟩ := good a
    refine ⟨2*t+1,trivial,half_of_tail ?_⟩
    intro i hi
    rw [ht f hf.1 i (by omega)]
  intro test
  apply (pointwise_iff_correct h).mpr
  intro a
  obtain ⟨t,ht,_⟩ := test.settles h (guess_zero_legal h a)
  exact ⟨a+t,ht⟩

theorem pointwise_iff_adaptive_half (h : Star u v) (A : Nat) :
    Pointwise u v ↔ AdaptiveHalf u v A (fun _ => True) := by
  constructor
  · intro good a _ f hf
    obtain ⟨t,ht⟩ := good a
    refine ⟨2*t+1,trivial,half_of_tail ?_⟩
    intro i hi
    rw [ht f hf.1 i (by omega)]
  exact fun test => (pointwise_iff_adaptive h A).mpr test.pass

theorem uniform_iff_adaptive (h : Star u v) (A : Nat) :
    (∃ c, PaperBound u v c) ↔ ∃ N, Adaptive u v A (fun m => m ≤ N) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_,(adaptive_of_bound h hc A).pass⟩
  rintro ⟨N,test⟩
  exact ⟨_,test.bound h⟩

theorem uniform_iff_adaptive_half (h : Star u v) (A : Nat) :
    (∃ c, PaperBound u v c) ↔ ∃ N, AdaptiveHalf u v A (fun m => m ≤ N) := by
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨_,adaptive_of_bound h hc A⟩
  rintro ⟨N,test⟩
  exact ⟨_,test.pass.bound h⟩

/-- In the nonuniform case arbitrarily late starts do arbitrarily
badly at *every* prefix up to the requested horizon. -/
theorem unbounded_iff_all_prefixes (h : Star u v) :
    (¬ ∃ c, PaperBound u v c) ↔
    ∀ A N, ∃ a, A ≤ a ∧ ∃ f, Legal u v a f ∧
      ∀ m, m ≤ N → quota u * m ≤ blockWidth u * errors f (value u v) a m := by
  constructor
  · intro bad A N
    apply Classical.byContradiction
    intro fail
    apply bad
    apply (uniform_iff_adaptive h A).mpr
    refine ⟨N,?_⟩
    intro a ha f hf
    apply Classical.byContradiction
    intro none
    apply fail
    exact ⟨a,ha,f,hf,fun m hm => Nat.le_of_not_gt (fun e => none ⟨m,hm,e⟩)⟩
  intro run bound
  obtain ⟨N,test⟩ := (uniform_iff_adaptive h 0).mp bound
  obtain ⟨a,ha,f,hf,loss⟩ := run 0 N
  obtain ⟨m,hm,e⟩ := test a ha f hf
  exact Nat.not_lt_of_ge (loss m hm) e

theorem failure_iff_all_prefixes (h : Star u v) :
    (¬ Pointwise u v) ↔
    ∀ A, ∃ a, A ≤ a ∧ ∃ f, Legal u v a f ∧
      ∀ m, quota u * m ≤ blockWidth u * errors f (value u v) a m := by
  constructor
  · intro bad A
    apply Classical.byContradiction
    intro fail
    apply bad
    apply (pointwise_iff_adaptive h A).mpr
    intro a ha f hf
    apply Classical.byContradiction
    intro none
    apply fail
    exact ⟨a,ha,f,hf,fun m => Nat.le_of_not_gt (fun e => none ⟨m,trivial,e⟩)⟩
  intro run good
  obtain ⟨a,ha,f,hf,loss⟩ := run 0
  obtain ⟨m,_,e⟩ := (pointwise_iff_adaptive h 0).mp good a ha f hf
  exact Nat.not_lt_of_ge (loss m) e

/-- Concatenating nonempty successful pieces until the first crossing
of L gives an overshoot strictly smaller than N. -/
theorem AdaptiveHalf.reach (test : AdaptiveHalf u v A (fun m => m ≤ N))
    (h : Star u v) (ha : A ≤ a) (hf : Legal u v a f) (L : Nat) :
    ∃ m, L ≤ m ∧ m < L+N ∧ 2*errors f (value u v) a m ≤ m := by
  induction L using Nat.strongRecOn generalizing a with
  | ind L ih =>
    obtain ⟨m,hm,pos,e⟩ := test a ha f hf
    by_cases le : L ≤ m
    · by_cases dz : L = 0
      · refine ⟨0,by omega,by omega,?_⟩
        exact Nat.le_refl 0
      exact ⟨m,le,by omega,e⟩
    obtain ⟨n,hn,small,e'⟩ := ih (L-m) (by omega) (a := a+m) (by omega)
      (Sparse.legal_later h.pos.1 h.pos.2 hf m)
    refine ⟨m+n,by omega,by omega,?_⟩
    rw [errors_append]
    omega

/-- A smaller conversion factor is available for the half-accuracy
test. We only start counting after the optional initial cutoff A. -/
theorem AdaptiveHalf.bound (test : AdaptiveHalf u v A (fun m => m ≤ N))
    (h : Star u v) : PaperBound u v (deadline u (A+threshold u+N-1)) := by
  apply restore h
  intro a
  have hf := Sparse.legal_later h.pos.1 h.pos.2 (guess_zero_legal h a) A
  obtain ⟨m,large,small,e⟩ := test.reach h (by omega) hf (threshold u)
  have hg := real_follows h.pos.1 h.pos.2 (a+A)
  have le : a+A+m ≤ a+(A+threshold u+N-1) := by omega
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (majority14 hf.1 hg large e).later le
  exact (majority23 hf.1 hg large e).later le

end IMark.Long.SplitCount
