import IMark.Research.CascadeLift
import IMark.Research.PredecessorBounds

/-!
# A quantitative shell theorem from a finite branching rule

The proof starts just above a power of the descent rate. The
bounded-ratio window theorem finds a losing multiple of five there.
The exponent 47 absorbs the fixed precision and the window ratio.
-/

namespace IMark.Long.Cascade

open Mantissa OutcomeLoss

variable {u v k N H C T : Nat}

private theorem locate (g : Rank.Star u v) (h : Rank.Pointwise u v) (pos : 1 ≤ T) :
    ∃ m, T ≤ m ∧ m ≤ 400*T ∧ center u v m := by
  have any := (Stars.pointwise_iff_five g).mp h (5*T)
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨_,lo,hi,⟨m,rfl⟩,good⟩ := (Predecessor.window14 _).mp any
    exact ⟨m,by omega,by omega,good⟩
  obtain ⟨_,lo,hi,⟨m,rfl⟩,good⟩ := (Predecessor.window23 _).mp any
  exact ⟨m,by omega,by omega,good⟩

def exponent (C : Nat) := (C+1)*18+47

private theorem budget (C : Nat) (hk : 1 ≤ k) :
    16*(400*source (rate C^(9*k))) ≤ 3^(exponent C*k) := by
  let e := (C+1)*(9*k)
  have eq : rate C ^ (9*k) = 3^e := by
    unfold rate e
    rw [← Nat.pow_mul]
  have scale : 16*(400*4000000000000000000) ≤ 3^47 := by decide +kernel
  have normalize (D : Nat) : source D = 4000000000000000000*(D*D) := by
    unfold source
    rw [show 4000000000000000000 = 1000000000000000000*(2*2) by decide]
    ac_rfl
  rw [normalize,eq,← Nat.pow_add,← Nat.mul_assoc 400,← Nat.mul_assoc 16]
  have le := Nat.mul_le_mul_right (3^(e+e)) scale
  rw [← Nat.pow_add] at le
  apply Nat.le_trans le
  apply Nat.pow_le_pow_right (by decide)
  unfold exponent e
  rw [Nat.add_mul ((C+1)*18) 47 k,← Nat.mul_assoc _ 9 k,
    Nat.mul_right_comm (C+1) 9 k,Nat.mul_right_comm (C+1) 18 k]
  omega

/-- Every sufficiently late multiplicative interval has k separated
extra losses. The dependence on the requested spacing H is linear. -/
theorem shell (g : Rank.Star u v) (b : Supply (center u v) C)
    (hp : Rank.Pointwise u v) (k H N : Nat) (hk : 1 ≤ k) (hh : 1 ≤ H)
    (large : H*3^(exponent C*k) ≤ N) :
    Packed (OutcomeLoss.extra u v) N k H := by
  let D := rate C ^ (9*k)
  have pos : 1 ≤ D := Nat.pow_pos (rate_pos C)
  have enough : D ≤ source D := Nat.le_trans (Nat.le_mul_of_pos_left D (by decide))
    (source_big pos)
  obtain ⟨n,lo,hi,h⟩ := locate g hp (Nat.le_trans pos enough)
  have term := collect b (show 1 ≤ 9*k by omega) (Nat.le_trans enough lo) h
  have tall : 16*n ≤ 3^(exponent C*k) :=
    Nat.le_trans (Nat.mul_le_mul_left 16 hi) (budget C hk)
  exact term.pack g lo hh (Nat.le_trans (Nat.mul_le_mul_left H tall) large)

theorem Packed.card {P : Nat → Prop} (h : Packed P N k H) (hh : 1 ≤ H)
    (L : List Nat) (cover : ∀ x, N ≤ x → x < 3457*N → P x → x ∈ L) :
    k ≤ L.length := by
  obtain ⟨f,good,sep⟩ := h
  let S := (List.range k).map f
  have distinct : S.Nodup := by
    unfold S
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    have := sep i j ij hj
    omega
  have sub : S ⊆ L := by
    intro x hx
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hx
    obtain ⟨l,r,p⟩ := good i (List.mem_range.mp m)
    exact cover _ l r p
  simpa [S] using distinct.length_le_of_subset sub

theorem pointwise_of_packed (g : Rank.Star u v) (h : LogPacked (OutcomeLoss.extra u v)) :
    Rank.Pointwise u v := by
  apply Classical.byContradiction
  intro no
  obtain ⟨C,_,found⟩ := h
  obtain ⟨K,low⟩ := (often_iff_failure g).mpr no 3457
  obtain ⟨n,hn,L,small,all⟩ := low (1*3^(C*(K+1)))
  have high := (found (K+1) 1 n (by omega) (by decide) hn).card (by decide)
    L (fun x l r p => (all x).mpr ⟨l,r,p⟩)
  omega

end IMark.Long.Cascade
