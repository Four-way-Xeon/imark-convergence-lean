import IMark.Research.ComplexityRectangle
import IMark.Research.TernaryCommon

/-!
# Two consequences of a uniform bound

For any positive step T, the zeros on multiples of T have a colour
class with bounded gaps on arbitrarily long stretches of multipliers.
That same class has simultaneous visits at common ternary scales.

For step five a direct counting argument gives a linear denominator.
A run of centre indices with no zero at the centre or either legal
division supports a persistent guessed zero. Each true centre zero
can cover at most three such indices.
-/

namespace IMark.Long.MultipleDensity

open PebbleScale Tracks

variable {u v c T a b K : Nat}

/-- The colour is a function of the multiplier m in the heap T*m.
Thus it can also depend on any data computed from the heap. -/
theorem RectCover.coloured (h : RectCover u v a b) (hT : 0 < T) (hK : 0 < K)
    (colour : Nat → Nat) (small : ∀ m, colour m < K) :
    ∃ z L, z < K ∧ Stretches (fun m => value u v (T*m) = 0 ∧ colour m = z) L ∧
      CommonScales (fun m => value u v (T*m) = 0 ∧ colour m = z) := by
  let D := 2^a*3^b
  let F (i m : Nat) := 0 < i/K ∧ value u v (T*((i/K)*m)) = 0 ∧ colour ((i/K)*m) = i%K
  have cover (m : Nat) (hm : 0 < m) : ∃ i, i < (D+1)*K ∧ F i m := by
    obtain ⟨s,hs,t,ht,hz⟩ := h (T*m) (Nat.mul_pos hT hm)
    let d := 2^s*3^t
    let z := colour (d*m)
    have hd : d ≤ D := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hs)
      (Nat.pow_le_pow_right (by decide) ht)
    have lo : 0 < d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have div : (z+K*d)/K = d := by
      rw [Nat.add_mul_div_left z d hK, Nat.div_eq_of_lt (small _), Nat.zero_add]
    refine ⟨z+K*d,(Nat.div_lt_iff_lt_mul hK).mp (by rw [div]; omega),?_⟩
    unfold F
    rw [div,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small _)]
    refine ⟨lo,?_,rfl⟩
    rwa [Nat.mul_comm d m,← Nat.mul_assoc]
  obtain ⟨i,L,_,st,com⟩ := common_piece F cover
  obtain ⟨_,_,tryOne⟩ := st 1 0
  obtain ⟨_,_,_,hi⟩ := tryOne 0 (by decide)
  have incl (k : Nat) (hk : F i k) :
      value u v (T*((i/K)*k)) = 0 ∧ colour ((i/K)*k) = i%K := hk.2
  exact ⟨i%K,_,Nat.mod_lt i hK,st.dilate hi.1 incl,com.dilate hi.1 incl⟩

theorem coloured_multiples (g : Rank.Star u v) (hc : PaperBound u v c)
    (hT : 0 < T) (hK : 0 < K) (colour : Nat → Nat) (small : ∀ m, colour m < K) :
    ∃ z L, z < K ∧ Stretches (fun m => value u v (T*m) = 0 ∧ colour m = z) L ∧
      CommonScales (fun m => value u v (T*m) = 0 ∧ colour m = z) := by
  have h5 : u+v = 5 := by rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  obtain ⟨_,_,_,h⟩ := small_rectangle g.pos.1 g.pos.2 h5 hc
  exact h.coloured hT hK colour small

/-- A zero among the centres 5*m covers the indices m, 2*m and 3*m.
Every window of this length in the positive integers meets the cover. -/
theorem centre_window (g : Rank.Star u v) (hc : PaperBound u v c) (a : Nat) :
    ∃ m d : Nat, 0 < m ∧ 1 ≤ d ∧ d ≤ 3 ∧
      a < d*m ∧ d*m ≤ a+((c-v)/5+1) ∧ value u v (5*m) = 0 := by
  by_cases ha : a = 0
  · refine ⟨1,1,by decide,by decide,by decide,by omega,by omega,?_⟩
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide +kernel
  have five : u+v = 5 := by rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl
  let r := (c-v)/5+1
  apply Classical.byContradiction
  intro bad
  have free (j : Nat) (hj : 0 < j) (hk : j ≤ r) :
      0 ∉ divValues u v (5*a+j*(u+v)) := by
    rw [five]
    intro gate
    rcases gate_cases gate with ⟨hd,hz⟩ | ⟨hd,hz⟩
    · refine bad ⟨(a+j)/2,2,by omega,by decide,by decide,by omega,by omega,?_⟩
      rwa [show 5*((a+j)/2) = (5*a+j*5)/2 by omega]
    · refine bad ⟨(a+j)/3,3,by omega,by decide,by decide,by omega,by omega,?_⟩
      rwa [show 5*((a+j)/3) = (5*a+j*5)/3 by omega]
  have last : value u v (5*a+r*(u+v)) ≠ 0 := by
    intro hz
    refine bad ⟨a+r,1,by omega,by decide,by decide,by omega,by omega,?_⟩
    rwa [show 5*(a+r) = 5*a+r*(u+v) by rw [five]; omega]
  have := track_bound g.pos.1 g.pos.2 hc (by omega : v ≤ 5*a+1) free last
  rw [five] at this
  unfold r at this
  omega

/-- The lower bound holds for every finite prefix, with no loss for
an initial exceptional segment. The denominator grows linearly in c. -/
theorem linear_five (g : Rank.Star u v) (hc : PaperBound u v c) (N : Nat) :
    N / ((c-v)/5+1) ≤ 3*tally u v 5 N := by
  let R := (c-v)/5+1
  let L := indices u v 5 N
  let cover := L ++ L.map (2*·) ++ L.map (3*·)
  have pick (i : Nat) : ∃ x : Nat, i < N/R →
      x ∈ cover ∧ i*R < x ∧ x ≤ (i+1)*R := by
    obtain ⟨m,d,hm,hd,hd',lo,hi,hz⟩ := centre_window g hc (i*R)
    refine ⟨d*m,?_⟩
    intro hi'
    have bound : (i+1)*R ≤ N := (Nat.le_div_iff_mul_le (by unfold R; omega)).mp hi'
    rw [Nat.succ_mul] at bound ⊢
    have hl : m ∈ L := mem_indices.mpr
      ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (by omega),hm,hz⟩
    refine ⟨?_,lo,hi⟩
    unfold cover
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (by simpa using hl))))
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
        (List.mem_map.mpr ⟨m,hl,rfl⟩))))
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨m,hl,rfl⟩))
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  let hits := (List.range (N/R)).map f
  have unique : hits.Nodup := by
    unfold hits
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    have lo := (hf j hj).2.1
    have up := (hf i hi).2.2
    have le := Nat.mul_le_mul_right R (show i+1 ≤ j from ij)
    omega
  have sub : hits ⊆ cover := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact (hf i (List.mem_range.mp hi)).1
  have h := unique.length_le_of_subset sub
  simp only [hits,List.length_map,List.length_range,cover,List.length_append] at h
  change N/R ≤ 3*L.length
  omega

private theorem image_cases {m d : Nat} (hd : 1 ≤ d) (hu : d ≤ 3) :
    d*m = m ∨ d*m = 2*m ∨ d*m = 3*m := by
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl <;> simp

/-- In the final third of [1,N] no two indices can be covered by the
same centre zero. Distinct elements of {m,2m,3m} have ratio at least
3/2. All the contributing centres are strictly above 2*N/9. -/
theorem shell_five (g : Rank.Star u v) (hc : PaperBound u v c) (N : Nat) :
    tally u v 5 (2*N/9) + N/(3*((c-v)/5+1)) ≤ tally u v 5 N := by
  let R := (c-v)/5+1
  let q := N/(3*R)
  let A := N-q*R
  have hq : 3*(q*R) ≤ N := by
    rw [Nat.mul_left_comm]
    exact Nat.div_mul_le_self _ _
  have ha : 2*N ≤ 3*A := by unfold A; omega
  have endpt : A+q*R = N := by unfold A; omega
  have pick (i : Nat) : ∃ m : Nat, i < q →
      m ∈ indices u v 5 N ∧ 2*N/9 < m ∧ ∃ d : Nat, 1 ≤ d ∧ d ≤ 3 ∧
        A+i*R < d*m ∧ d*m ≤ A+(i+1)*R := by
    obtain ⟨m,d,hm,hd,hu,lo,hi,hz⟩ := centre_window g hc (A+i*R)
    refine ⟨m,?_⟩
    intro ij
    have he := Nat.mul_le_mul_right R (show i+1 ≤ q from ij)
    have h : d*m ≤ A+(i+1)*R := by
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact hi
    have := image_cases (m := m) hd hu
    exact ⟨mem_indices.mpr ⟨by omega,hm,hz⟩,by omega,d,hd,hu,lo,h⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  let hits := (List.range q).map f
  have unique : hits.Nodup := by
    unfold hits
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    obtain ⟨d,dl,dh,lo,hi⟩ := (hf i hi).2.2
    obtain ⟨t,tl,th,lo',hi'⟩ := (hf j hj).2.2
    have im := image_cases (m := f i) dl dh
    have jm := image_cases (m := f j) tl th
    have gap := Nat.mul_le_mul_right R (show i+1 ≤ j from ij)
    have top := Nat.mul_le_mul_right R (show j+1 ≤ q from hj)
    omega
  have both : (indices u v 5 (2*N/9) ++ hits).Nodup := by
    refine List.nodup_append.mpr ⟨?_,unique,?_⟩
    · exact List.Nodup.sublist List.filter_sublist List.nodup_range
    intro m hm z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact Nat.ne_of_lt (Nat.lt_of_le_of_lt (mem_indices.mp hm).1
      (hf i (List.mem_range.mp hi)).2.1)
  have sub : indices u v 5 (2*N/9) ++ hits ⊆ indices u v 5 N := by
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨_,hz⟩ := mem_indices.mp hm
      exact mem_indices.mpr ⟨by omega,hz⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact (hf i (List.mem_range.mp hi)).1
  simpa only [tally,List.length_append,hits,List.length_map,List.length_range]
    using both.length_le_of_subset sub

/-- Iterating the disjoint-shell inequality gives leading coefficient
3/(7*R), where R=(c-v)/5+1. The finite-prefix error is logarithmic. -/
theorem iterated_five (g : Rank.Star u v) (hc : PaperBound u v c) (N : Nat) :
    3*N ≤ 7*((c-v)/5+1)*(tally u v 5 N + (N+1).log2) := by
  let R := (c-v)/5+1
  change 3*N ≤ 7*R*(tally u v 5 N + (N+1).log2)
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases zero : N = 0
    · rw [zero]; exact Nat.zero_le _
    let M := 2*N/9
    let q := N/(3*R)
    have digit : (M+1).log2 + 1 ≤ (N+1).log2 := by
      rw [← Nat.log2_two_mul (by omega),Nat.le_log2 (by omega)]
      exact Nat.le_trans (Nat.log2_self_le (by omega)) (by unfold M; omega)
    have lower := ih M (by unfold M; omega)
    have count : tally u v 5 M + q ≤ tally u v 5 N := shell_five g hc N
    have mod := Nat.mod_lt N (by unfold R; omega : 0 < 3*R)
    have eq : N%(3*R)+3*(R*q) = N := by
      rw [← Nat.mul_assoc]
      exact Nat.mod_add_div _ _
    have estimate : 3*N ≤ 3*M + 7*R*(q+1) := by
      rw [Nat.mul_succ, Nat.mul_assoc 7 R q]
      unfold M
      omega
    calc
      3*N ≤ 3*M + 7*R*(q+1) := estimate
      _ ≤ 7*R*(tally u v 5 M+(M+1).log2) + 7*R*(q+1) := Nat.add_le_add_right lower _
      _ ≤ 7*R*(tally u v 5 N+(N+1).log2) := by
        rw [← Nat.mul_add]
        exact Nat.mul_le_mul_left _ (by omega)

end IMark.Long.MultipleDensity
