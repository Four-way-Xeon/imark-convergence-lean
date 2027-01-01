import IMark.Research.TernarySamples23
import IMark.Research.SparseTwelveDensity

/-!
# Counting simultaneous hits in a prefix

Each projection has at most two losing sources per hit. In the odd
case two of the nominal candidates are related by a legal division
by two, so one slot can represent the two alternatives.
-/

namespace IMark.Long.TernarySamples23

open Tracks IMark.Ternary

variable {m y c : Nat} {s : Bool}

private def choose (d n : Nat) :=
  if 2*d ∣ n ∧ value 2 3 (60*(n/(2*d))) = 0 then n/(2*d) else n/d

private theorem small (hz : value 2 3 (60*m) = 0)
    (d : Nat) (hd : 0 < d) : choose d (2*d*m) = m := by
  have div : 2*d ∣ 2*d*m := Nat.dvd_mul_right _ _
  have eq := Nat.mul_div_cancel_left m (show 0 < 2*d by omega)
  unfold choose
  rw [eq,ite_eq_left ⟨div,hz⟩]

private theorem large (hm : 0 < m) (hz : value 2 3 (60*m) = 0)
    (d : Nat) (hd : 0 < d) : choose d (d*m) = m := by
  unfold choose
  split
  · rename_i h
    obtain ⟨div,hz'⟩ := h
    have ch := Nat.mul_div_cancel' div
    rw [Nat.mul_assoc,Nat.mul_left_comm 2 d] at ch
    have eq := Nat.eq_of_mul_eq_mul_left hd ch
    exact False.elim (quotient_ne (.inl rfl) (by omega)
      (by rwa [show 2*(60*(d*m/(2*d)))=60*m by omega]) hz')
  exact Nat.mul_div_cancel_left _ hd

private def sources (s : Bool) (y : Nat) : List Nat :=
  if s then
    if 2 ∣ y then [y/18,y/6] else [(y+1)/12,choose 2 (y+1)]
  else
    if 2 ∣ y then [y/18,(y+1)/9] else [(y+1)/2,choose 9 (y+1)]

private theorem size (s : Bool) (y : Nat) : (sources s y).length = 2 := by
  unfold sources
  split <;> split <;> rfl

private theorem covered (hm : 0 < m) (hz : value 2 3 (60*m) = 0)
    (h : Picks s m y) : m ∈ sources s y := by
  unfold Picks at h
  unfold sources
  split at h
  · rename_i st
    rw [ite_eq_left st]
    split
    · simp;omega
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases h with e|e|e|e|e
    · exact .inl (by omega)
    · right
      rw [show y+1=2*2*m by omega,small hz _ (by decide)]
    · omega
    · omega
    right
    rw [show y+1=2*m by omega,large hm hz _ (by decide)]
  rename_i st
  rw [ite_eq_right st]
  split
  · simp;omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases h with e|e|e|e
  · right
    rw [show y+1=2*9*m by omega,small hz _ (by decide)]
  · omega
  · exact .inl (by omega)
  right
  rw [show y+1=9*m by omega,large hm hz _ (by decide)]

/-- The additive one accounts for the heap of size zero. -/
theorem count (s : Bool) (N : Nat) :
    tally (fun m => value 2 3 (60*m) = 0) (N/18) ≤ 1 + 2*tally (Hit s) N := by
  let src := (List.range (N/18)).filter fun m => decide (value 2 3 (60*m) = 0)
  let dst := (List.range N).filter fun y => decide (Hit s y)
  let all := 0 :: dst.flatMap (sources s)
  have nd : src.Nodup := List.nodup_range.filter _
  have sub : src ⊆ all := by
    intro m e
    obtain ⟨lt,eq⟩ := List.mem_filter.mp e
    have hm := List.mem_range.mp lt
    have hz := of_decide_eq_true eq
    by_cases empty : m=0
    · exact List.mem_cons.mpr (.inl empty)
    obtain ⟨y,hp,hy⟩ := Local.projection s (by omega) hz
    have hi := (hp.range (by omega)).2
    apply List.mem_cons.mpr
    exact .inr (List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true hy⟩,covered (by omega) hz hp⟩)
  have len : all.length = 1+2*dst.length := by
    simp only [all,List.length_cons,List.length_flatMap,size,
      List.map_const',List.sum_replicate_nat]
    omega
  exact Nat.le_trans (nd.length_le_of_subset sub) (Nat.le_of_eq len)

/-- A positive lower bound for every prefix, conditional on a
uniform convergence bound for numerical play. -/
theorem frequent (s : Bool) (hc : PaperBound 2 3 c) (N : Nat) :
    N/(36*(4677*Train.Bands.width 3 c)) ≤ tally (Hit s) N := by
  let W := 4677*Train.Bands.width 3 c
  let A := tally (Hit s) N
  have pos : 0 < W := by unfold W Train.Bands.width;omega
  have h : N/18/W ≤ 1+2*A :=
    Nat.le_trans (Train.count_sixty (.inr ⟨rfl,rfl⟩) hc (N/18)) (count s N)
  have lt := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le h)
  rw [Nat.succ_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at lt
  change N/(36*W) ≤ A
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0 < 36*W by omega)).mpr
  rw [Nat.succ_mul,Nat.mul_left_comm A 36 W]
  omega

theorem density (s : Bool) (hc : PaperBound 2 3 c) : LowerDensity (Hit s) := by
  let W := 36*(4677*Train.Bands.width 3 c)
  have pos : 0 < W := by unfold W Train.Bands.width;omega
  refine ⟨2*W,W,by omega,?_⟩
  intro N hn
  have le : N/W ≤ tally (Hit s) N := frequent s hc N
  have one := (Nat.le_div_iff_mul_le pos).mpr (by simpa using hn : 1*W ≤ N)
  have growth := Nat.lt_mul_div_succ N pos
  have h := Nat.mul_le_mul_left W (show N/W+1 ≤ 2*tally (Hit s) N by omega)
  rw [Nat.mul_left_comm W 2] at h
  rw [Nat.mul_assoc]
  omega

end IMark.Long.TernarySamples23
