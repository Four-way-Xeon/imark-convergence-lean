import IMark.Research.RayBirthProject
import IMark.Research.Cascade

/-!
# Many simultaneous marks on every sufficiently late wide band

A bounded rational projection has finite fibres, with an elementary
uniform bound. Transfer the separated extra losses from Cascade to odd
marks. No assumption about independence of different events is needed.
-/

namespace IMark.Long.Rank.Phase14.Exit

open IMark.Ternary

namespace Fibre

def bound (K : Nat) := (K+1)*((K+1)*(2*K+1))
def reach (K : Nat) := K*(3457*(2*K)+1)

def candidates (K y : Nat) := (List.range (K+1)).flatMap fun a =>
  (List.range (K+1)).flatMap fun b =>
    (List.range (2*K+1)).map fun j => (b*y+K-j)/a

theorem candidate_count (K y : Nat) : (candidates K y).length = bound K := by
  simp only [candidates,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat,bound]

variable {P Q : Nat → Prop} {x y a b K N M k : Nat}

theorem mem (pa : 0 < a) (ha : a ≤ K) (hb : b ≤ K)
    (l : a*x ≤ b*y+K) (u : b*y ≤ a*x+K) : x ∈ candidates K y := by
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr
    ⟨b,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨b*y+K-a*x,List.mem_range.mpr (by omega),?_⟩⟩⟩
  rw [Nat.sub_sub_self l,Nat.mul_div_cancel_left _ pa]

theorem limits (pos : 0 < K) (hn : 0 < N) (lo : 2*K*N ≤ x)
    (hi : x < 3457*(2*K*N)) (pa : 0 < a) (ha : a ≤ K) (pb : 0 < b) (hb : b ≤ K)
    (l : a*x ≤ b*y+K) (u : b*y ≤ a*x+K) : N ≤ y ∧ y < reach K*N := by
  constructor
  · apply Nat.le_of_not_gt
    intro t
    have h := Nat.mul_lt_mul_of_pos_left t pos
    have := Nat.mul_le_mul_right y hb
    have := Nat.le_mul_of_pos_left x pa
    have := Nat.le_mul_of_pos_right K hn
    rw [Nat.mul_assoc] at lo
    omega
  have h := Nat.mul_lt_mul_of_pos_left hi pos
  have := Nat.mul_le_mul_right x ha
  have := Nat.le_mul_of_pos_left y pb
  have := Nat.le_mul_of_pos_right K hn
  unfold reach
  rw [Nat.mul_assoc K,Nat.add_mul,Nat.one_mul,Nat.mul_assoc 3457,Nat.mul_add]
  omega

variable [DecidablePred Q]

private def band (Q : Nat → Prop) [DecidablePred Q] (n m : Nat) :=
  (List.range m).filter fun y => decide (n ≤ y ∧ Q y)

private theorem band_size (lo : N ≤ M) :
    (band Q N M).length + tally Q N = tally Q M := by
  induction M with
  | zero => rw [show N=0 by omega]; rfl
  | succ m ih =>
    by_cases l : N ≤ m
    · have step := ih l
      unfold band tally at *
      rw [List.range_succ,List.filter_append,List.filter_append,List.length_append,
        List.length_append]
      by_cases q : Q m <;> simp [l,q] at step ⊢ <;> omega
    rw [show N=m+1 by omega]
    have empty : band Q (m+1) (m+1) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z mem
      obtain ⟨a,b⟩ := List.mem_filter.mp mem
      have := List.mem_range.mp a
      have := (of_decide_eq_true b).1
      omega
    rw [empty,List.length_nil,Nat.zero_add]

private theorem all_size (dst : List Nat) :
    (dst.flatMap (candidates K)).length = bound K*dst.length := by
  simp only [List.length_flatMap,candidate_count,List.map_const',List.sum_replicate_nat]
  exact Nat.mul_comm _ _

theorem many (proj : ∀ x, K ≤ x → P x →
    ∃ y a b : Nat, Q y ∧ 0 < a ∧ a ≤ K ∧ 0 < b ∧ b ≤ K ∧
      a*x ≤ b*y+K ∧ b*y ≤ a*x+K)
    (pos : 0 < K) (hn : 0 < N)
    (packed : Cascade.Packed P (2*K*N) (bound K*k) 1) :
    k + tally Q N ≤ tally Q (reach K*N) := by
  let dst := band Q N (reach K*N)
  have cap : bound K*k ≤ (dst.flatMap (candidates K)).length := by
    apply packed.card (by decide)
    intro x lo hi p
    have := Nat.le_mul_of_pos_right (2*K) hn
    obtain ⟨y,a,b,q,pa,ha,pb,hb,l,u⟩ := proj x (by omega) p
    obtain ⟨low,high⟩ := limits pos hn lo hi pa ha pb hb l u
    exact List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr
      ⟨List.mem_range.mpr high,decide_eq_true ⟨low,q⟩⟩,mem pa ha hb l u⟩
  rw [all_size] at cap
  have pb : 0 < bound K := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have enough : k ≤ dst.length := Nat.le_of_mul_le_mul_left cap pb
  have wide : 0 < reach K := Nat.mul_pos pos (by omega)
  have eq : dst.length + tally Q N = tally Q (reach K*N) :=
    band_size (Nat.le_mul_of_pos_left N wide)
  omega

end Fibre

theorem wide_marks (pw : Pointwise 1 4) :
    ∃ C H : Nat, 0 < C ∧ 0 < H ∧ ∀ k N : Nat, 0 < k → 3^(C*k) ≤ N →
      k + tally Marked N ≤ tally Marked (H*N) := by
  obtain ⟨K,pos,pr⟩ := extra_marked
  have pb : 0 < Fibre.bound K := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  refine ⟨875*Fibre.bound K,Fibre.reach K,Nat.mul_pos (by decide) pb,Nat.mul_pos pos (by omega),?_⟩
  intro k N pk hi
  have pn : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hi
  apply Fibre.many pr pos pn
  apply Cascade.packed (Or.inl ⟨rfl,rfl⟩) pw _ _ _ (Nat.mul_pos pb pk) (by decide)
  rw [Nat.one_mul,show Cascade.shellCost 1=875 by decide,←Nat.mul_assoc]
  exact Nat.le_trans hi (Nat.le_mul_of_pos_left _ (by omega))

end IMark.Long.Rank.Phase14.Exit
