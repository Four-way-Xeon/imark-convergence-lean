import IMark.Research.GrowthWeight
import IMark.Research.ComplexityGapGraph

/-!
# A quartic state bound from aligned valuation words

A base-b predictor with N states cannot follow the valuation word on
one progression of length 2n²+54n, where n=275bN+1. Align the first
sample with the start of a digit block, up to a common residue below
five. Among N+1 starts spaced by five blocks, two have the same prefix
state. The long common suffix contradicts the separation theorem.

It suffices to distinguish values one and two. Consequently the weight
bound is quartic in N even for a single suitable bit of the Grundy word.
-/

namespace IMark.Long.OffsetGrid.WeightAccuracy

open Rank GrowthWeight GrowthBits Complexity IMark.Pair

variable {u v b N a n k x : Nat} {f F : Nat → Nat}

def scale (b N : Nat) := 275*b*N+1
def span (n : Nat) := 2*n^2+54*n
def limit (b N : Nat) := 20000000*(span (scale b N))^2

private theorem injective (sep : f 1 ≠ f 2) {i j : Bool}
    (eq : f (symbol i) = f (symbol j)) : i=j := by
  cases i <;> cases j
  · rfl
  · exact False.elim (sep eq)
  · exact False.elim (sep eq.symm)
  · rfl

private theorem align (a : Nat) (hp : 0 < n) :
    ∃ p t e, 0 < p ∧ 0 < t ∧ t ≤ n ∧ e < 5 ∧ a+5*t=n*p+e := by
  let p := a/n+1
  have lo : a < n*p := Nat.lt_mul_div_succ a hp
  have hi : n*p ≤ a+n := by
    unfold p
    rw [Nat.mul_succ]
    have := Nat.mul_div_le a n
    omega
  let t := (n*p-a+4)/5
  exact ⟨p,t,a+5*t-n*p,Nat.succ_pos _,by unfold t;omega,by unfold t;omega,
    by unfold t;omega,by unfold t;omega⟩

/-- The prediction starts at x and the comparison word starts at a.
The two origins may differ, so the result applies to every subword. -/
theorem mismatch (M : DigitMachine b N F) (hb : 1 < b) (sep : f 1 ≠ f 2)
    (hn : n=scale b N) (ha : 108*n ≤ a) (x : Nat) :
    ∃ t, 0 < t ∧ t ≤ span n ∧ F (x+5*t) ≠ f (symbol (bit (a+t))) := by
  apply Classical.byContradiction
  intro no
  have correct (t : Nat) (lo : 0 < t) (hi : t ≤ span n) :
      F (x+5*t)=f (symbol (bit (a+t))) :=
    Classical.byContradiction fun e => no ⟨t,lo,hi,e⟩
  have pn : 0 < n := by unfold scale at hn; omega
  obtain ⟨k,wide,near⟩ := next_power hb (show 0 < 275*n by omega)
  let B := b^k
  have small : N*B < n^2 := by
    apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left N near)
    rw [Nat.pow_two,show N*(b*(275*n))=275*b*N*n by ac_rfl]
    exact Nat.mul_lt_mul_of_pos_right (by unfold scale at hn;omega) pn
  have pos : 0 < B := Nat.pow_pos (by omega)
  have cap : B ≤ N*B := Nat.le_mul_of_pos_left B (by have := (M.state 0).isLt;omega)
  obtain ⟨p,t,e,pp,pt,lt,he,aligned⟩ := align x pos
  obtain ⟨i,j,ltij,hj,st⟩ := IMark.Gaps.collision (fun i => M.state (p+5*i))
  have ij := Nat.mul_lt_mul_of_pos_right ltij pos
  have top := Nat.mul_le_mul_right B hj
  have sample (z r : Nat) :
      B*(p+5*z)+(e+5*r)=x+5*(t+z*B+r) := by
    rw [Nat.mul_add B p,Nat.mul_left_comm B 5 z,Nat.mul_comm B z]
    omega
  have same : PairExample.Same (a+(t+i*B)) (a+(t+j*B)) (54*n) := by
    intro r hr
    have eq := M.aligned_blocks hb (by omega) (by omega) st
      (by omega : e+5*r < b^k)
    change F (B*(p+5*i)+(e+5*r))=F (B*(p+5*j)+(e+5*r)) at eq
    rw [sample,sample,correct _ (by omega) (by unfold span;omega),
      correct _ (by omega) (by unfold span;omega)] at eq
    rw [Nat.add_assoc,Nat.add_assoc a]
    exact injective sep eq
  have far := same.separation pn (by omega) (by omega)
  omega

theorem weight_lt (g : Star u v) (hb : 1 < b) (sep : f 1 ≠ f 2)
    (M : DigitMachine b N (fun n => f (value u v n))) (x : Nat) :
    weight u v x < limit b N := by
  apply Nat.lt_of_not_ge
  intro high
  let n := scale b N
  have hn : 0 < n := Nat.succ_pos _
  obtain ⟨a,ha,_,_,word⟩ := word_of_weight g (L := span n)
    (by unfold span;omega) (x := x) high
  obtain ⟨t,lo,hi,bad⟩ := mismatch M hb sep (rfl : n=scale b N)
    (a := a) (by unfold span at ha;omega) a
  exact bad (congrArg f (word t lo hi))

theorem not_automatic (g : Star u v) (hb : 1 < b) (sep : f 1 ≠ f 2)
    (high : Unbounded u v) : ¬ Automatic b (fun n => f (value u v n)) := by
  rintro ⟨N,⟨M⟩⟩
  obtain ⟨x,gt⟩ := high (limit b N)
  exact Nat.lt_asymm gt (weight_lt g hb sep M x)

theorem one_bit (g : Star u v) (hb : 1 < b) (high : Unbounded u v) :
    ¬ Automatic b (fun n => if value u v n=1 then 1 else 0) ∧
    ¬ Automatic b (fun n => value u v n%2) :=
  ⟨not_automatic (f := fun z => if z=1 then 1 else 0) g hb (by decide) high,
   not_automatic (f := (·%2)) g hb (by decide) high⟩

end IMark.Long.OffsetGrid.WeightAccuracy
