import IMark.Research.SparseTwelveInterior

/-!
# Counting zeros on multiples of sixty

For a thirty-multiplier x, the even case x = 2*y needs no projection.
In the odd case x = 2*k+1 the quotient of 36*x by d lies between
12*y-21 and 12*y+20. This leaves at most ⌈7*d/12⌉ possible k for
this scale. Summing those bounds gives 9,352 slots plus the even case.
-/

namespace IMark.Long.Train

open Rank IMark.Ternary

namespace Sixty

variable {u v d x y k r N : Nat}

private def slots (r : Nat) :=
  if scale12 r ≤ 2592 then (7*scale12 r+11)/12 else 0

private def firstIndex (d y : Nat) := (d*(12*y)+35-21*d)/72

private def candidates (y : Nat) : List Nat :=
  (2*y) :: (List.range 49).flatMap fun r =>
    (List.range (slots r)).map fun i => 2*(firstIndex (scale12 r) y+i)+1

private theorem candidate_count (y : Nat) : (candidates y).length = 9353 := by
  simp only [candidates,List.length_cons,List.length_flatMap,List.length_map,List.length_range]
  change ((List.range 49).map slots).sum+1 = 9353
  decide +kernel

private theorem odd_slot (hd : 0 < d) (lo : 36*(2*k+1)/d ≤ 12*y+20)
    (hi : 12*y ≤ 36*(2*k+1)/d+21) :
    firstIndex d y ≤ k ∧ k < firstIndex d y+(7*d+11)/12 := by
  have ht := (Nat.div_lt_iff_lt_mul hd).mp (show 36*(2*k+1)/d < 12*y+21 by omega)
  rw [Nat.add_mul,Nat.mul_comm (12*y)] at ht
  have hs := Nat.mul_le_mul_left d hi
  rw [Nat.mul_add,Nat.mul_comm d (36*(2*k+1)/d)] at hs
  have ht' := Nat.div_mul_le_self (36*(2*k+1)) d
  unfold firstIndex
  omega

private theorem odd_mem (hr : r < 49) (hs : scale12 r ≤ 2592)
    (lo : 36*(2*k+1)/scale12 r ≤ 12*y+20)
    (hi : 12*y ≤ 36*(2*k+1)/scale12 r+21) :
    2*k+1 ∈ candidates y := by
  have hd : 0 < scale12 r := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have bounds := odd_slot hd lo hi
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨r,List.mem_range.mpr hr,
    List.mem_map.mpr ⟨k-firstIndex (scale12 r) y,List.mem_range.mpr ?_,?_⟩⟩)
  · rw [slots,ite_eq_left hs]
    omega
  rw [Nat.add_sub_of_le bounds.1]

private theorem upper (hi : 12*y ≤ 36*x/d+21) (hx : x < N/3) :
    y < N := by
  have := Nat.div_le_self (36*x) d
  omega

private theorem raw_cover (lift : ∀ n, 57024 ≤ n → 6 ∣ n →
    value u v (5*n) = 0 → TwelveNear u v n)
    (hx : x < N/3) (hz : value u v (30*x) = 0) :
    x ∈ (List.range 4752).map (fun k => 2*k+1) ∨
      ∃ y, y < N ∧ value u v (60*y) = 0 ∧ x ∈ candidates y := by
  by_cases he : x%2 = 0
  · have eq : 30*x = 60*(x/2) := by omega
    rw [eq] at hz
    exact .inr ⟨x/2,by omega,hz,List.mem_cons.mpr (.inl (by omega))⟩
  by_cases hn : x < 9504
  · exact .inl (List.mem_map.mpr ⟨x/2,List.mem_range.mpr (by omega),by omega⟩)
  have hit : value u v (5*(6*x)) = 0 := by rwa [← Nat.mul_assoc]
  obtain ⟨r,_,hr,hs,lo,hi,⟨y,rfl⟩,z⟩ := lift (6*x) (by omega) (by omega) hit
  rw [← Nat.mul_assoc] at z
  rw [← Nat.mul_assoc 6 6] at lo hi
  refine .inr ⟨y,upper hi hx,z,?_⟩
  have eq : x = 2*(x/2)+1 := by omega
  rw [eq] at lo hi ⊢
  exact odd_mem hr hs lo hi

private theorem count_cover (lift : ∀ n, 57024 ≤ n → 6 ∣ n →
    value u v (5*n) = 0 → TwelveNear u v n) (N : Nat) :
    tally (fun x => value u v (30*x) = 0) (N/3) ≤
      4752+9353*tally (fun y => value u v (60*y) = 0) N := by
  let src := (List.range (N/3)).filter fun x => decide (value u v (30*x) = 0)
  let dst := (List.range N).filter fun y => decide (value u v (60*y) = 0)
  let cover := (List.range 4752).map (fun k => 2*k+1) ++ dst.flatMap candidates
  have nd : src.Nodup := List.nodup_range.filter _
  have sub : src ⊆ cover := by
    intro x hx
    obtain ⟨h,hz⟩ := List.mem_filter.mp hx
    rw [List.mem_range] at h
    apply List.mem_append.mpr
    rcases raw_cover lift h (of_decide_eq_true hz) with small|⟨y,hy,hit,pre⟩
    · exact .inl small
    exact .inr (List.mem_flatMap.mpr ⟨y,List.mem_filter.mpr
      ⟨List.mem_range.mpr hy,decide_eq_true hit⟩,pre⟩)
  have size : cover.length = 4752+9353*dst.length := by
    simp only [cover,List.length_append,List.length_map,List.length_range,List.length_flatMap,
      candidate_count,List.map_const',List.sum_replicate_nat]
    <;> omega
  exact size ▸ nd.length_le_of_subset sub

end Sixty

variable {u v c : Nat}

/-- A finite-prefix comparison valid without any convergence assumption. -/
theorem thirty_sixty_count (g : Star u v) (N : Nat) :
    tally (fun x => value u v (30*x) = 0) (N/3) ≤
      4752+9353*tally (fun y => value u v (60*y) = 0) N :=
  Sixty.count_cover (fun _ hn hd hp => twelve_of_six g hn hd hp) N

/-- A necessary lower bound for every prefix of the sixty-multipliers. -/
theorem count_sixty (g : Star u v) (hc : PaperBound u v c) (N : Nat) :
    N/(4677*Bands.width v c) ≤ tally (fun m => value u v (60*m) = 0) N := by
  let W := Bands.width v c
  let A := tally (fun m => value u v (60*m) = 0) N
  have big : 2660000 ≤ W := by unfold W Bands.width; omega
  have bound : 6*(N/3)/W ≤ 4752+9353*A :=
    Nat.le_trans (count_thirty g hc (N/3)) (thirty_sixty_count g N)
  have lt := (Nat.div_lt_iff_lt_mul (show 0 < W by omega)).mp (Nat.lt_succ_of_le bound)
  rw [Nat.succ_mul (4752+9353*A),Nat.add_mul 4752,Nat.mul_assoc 9353] at lt
  change N/(4677*W) ≤ A
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (show 0 < 4677*W by omega)).mpr
  rw [Nat.succ_mul,Nat.mul_left_comm A 4677 W]
  omega

theorem density_sixty (g : Star u v) (hc : PaperBound u v c) :
    LowerDensity (fun m => value u v (60*m) = 0) := by
  let W := 4677*Bands.width v c
  have hw : 0 < W := by unfold W Bands.width; omega
  refine ⟨2*W,W,by omega,?_⟩
  intro N hn
  have h : N/W ≤ tally (fun m => value u v (60*m) = 0) N := count_sixty g hc N
  have big := Nat.lt_mul_div_succ N hw
  have start := (Nat.le_div_iff_mul_le hw).mpr (by simpa using hn : 1*W ≤ N)
  have l := Nat.mul_le_mul_left W
    (show N/W+1 ≤ 2*tally (fun m => value u v (60*m) = 0) N by omega)
  rw [Nat.mul_left_comm W 2] at l
  rw [Nat.mul_assoc]
  omega


/-- Dilation preserves distinct witnesses and the half-open upper end. -/
theorem count_step60 (g : Star u v) (hc : PaperBound u v c) {d : Nat} (hd : d ∣ 60)
    (N : Nat) :
    (N/(60/d))/(4677*Bands.width v c) ≤ tally (fun m => value u v (d*m) = 0) N := by
  let k := 60/d
  have eq : d*k = 60 := Nat.mul_div_cancel' hd
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro e
    rw [e,Nat.mul_zero] at eq
    omega
  let src := (List.range (N/k)).filter fun y => decide (value u v (60*y) = 0)
  let dst := (List.range N).filter fun z => decide (value u v (d*z) = 0)
  have nd : src.Nodup := List.nodup_range.filter _
  have inj : Function.Injective (fun y => k*y) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left hk h
  have sub : src.map (fun y => k*y) ⊆ dst := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    obtain ⟨hy,hit⟩ := List.mem_filter.mp hy
    have lt := Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hy) hk
    have top := Nat.mul_div_le N k
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩
    rwa [← Nat.mul_assoc,eq]
  have nd' : (src.map (fun y => k*y)).Nodup :=
    List.Pairwise.map _ (fun _ _ ne h => ne (inj h)) nd
  have le := nd'.length_le_of_subset sub
  rw [List.length_map] at le
  exact Nat.le_trans (count_sixty g hc (N/k)) le

end IMark.Long.Train
