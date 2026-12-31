import IMark.Research.DyadicWeight
import IMark.Research.TernaryAutomatic

/-!
# Counting exceptional zeros by losing centres

There are two sources in the upper bound. A high-weight neighbourhood
forces twice the heap to lie within 30 of a multiple of 3^k. Otherwise
a bounded-cost projection leads to a losing multiple of five, with
both exponents less than 2k+14 and a bounded additive displacement.
The parameter k is free. No automaton or transport rule is assumed.
-/

namespace IMark.GrowthMass

open Long Long.OffsetGrid Ternary IMark.Dyadic

variable {u n k N : Nat}

instance extraDecidable (u : Nat) : DecidablePred (Extra u) := by
  intro n
  unfold Extra
  infer_instance

/-- Number of possible pairs of exponents times the width of the
displacement interval. This is O((k+1)^2 * 3^k). -/
def factor (k : Nat) := (2*k+14)^2 * (20*(4200*3^k)+11)

private def exceptionalBand (k N : Nat) :=
  (List.range ((2*N+30)/3^k+1)).flatMap fun i =>
    (List.range 61).map fun t => (3^k*i+t-30)/2

private def cloud (k : Nat) (L : List Nat) :=
  L.flatMap fun m =>
    (List.range (2*k+14)).flatMap fun i =>
      (List.range (2*k+14)).flatMap fun j =>
        (List.range (20*(4200*3^k)+11)).map fun t =>
          2^i*(3^j*(5*m))+t-(10*(4200*3^k)+5)

private theorem sizes (k N : Nat) (L : List Nat) :
    (exceptionalBand k N).length = 61*((2*N+30)/3^k+1) ∧
    (cloud k L).length = factor k * L.length := by
  simp only [exceptionalBand,cloud,List.length_flatMap,List.length_map,List.length_range,
    List.map_const',List.sum_replicate_nat,factor,Nat.pow_two]
  constructor <;> ac_rfl

private theorem in_band (hn : n < N) (h : ∃ z, 3^k ∣ z ∧ z ≤ 2*n+30 ∧ 2*n ≤ z+30) :
    n ∈ exceptionalBand k N := by
  obtain ⟨_,⟨i,rfl⟩,h₁,h₂⟩ := h
  have hi : i ≤ (2*N+30)/3^k :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide : 0 < 3))).mpr
      (by rw [Nat.mul_comm]; omega)
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr
    ⟨2*n+30-3^k*i,List.mem_range.mpr (by omega),by omega⟩⟩

private theorem exponent (k : Nat) : 8400*3^k < 2^(2*k+14) := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_comm]
  have le : 3^k ≤ (2^2)^k := Nat.pow_le_pow_left (by decide) k
  have := Nat.mul_le_mul_left 8400 le
  have := Nat.pow_pos (n := k) (by decide : 0 < 2^2)
  omega

private theorem in_cloud (hu : u = 1 ∨ u = 2) (hn : n < N) (big : 10*(4200*3^k)+10 < n)
    (y : Nat) (lo : n ≤ y+5*(4200*3^k)+5) (hi : y ≤ n+5*(4200*3^k)+5) (hd : 5 ∣ y)
    (low : weight u (5-u) y < 4200*3^k) :
    n ∈ cloud k ((List.range N).filter fun m => decide (value u (5-u) (5*m) = 0)) := by
  have star : Rank.Star u (5-u) := by rcases hu with rfl|rfl <;> simp [Rank.Star]
  obtain ⟨i,j,m,s,hz,he,hc⟩ := minimum star (n := y) (Or.inl hd)
  have pi : 0 < 2^i := Nat.pow_pos (by decide)
  have pj : 0 < 3^j := Nat.pow_pos (by decide)
  have h₁ := Nat.le_mul_of_pos_left (3^j+1) pi
  have h₂ := Nat.le_mul_of_pos_right (2^i) (show 0 < 3^j+1 by omega)
  have hi' : i < 2*k+14 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt (by omega) (exponent k))
  have h₃ : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
  have hj' : j < 2*k+14 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    (Nat.lt_of_le_of_lt (by omega) (exponent k))
  have cop : Nat.Coprime 5 (2^i*3^j) :=
    ((show Nat.Coprime 5 2 by decide).pow_right i).mul_right
      ((show Nat.Coprime 5 3 by decide).pow_right j)
  have hm : 5 ∣ m := by
    apply cop.dvd_of_dvd_mul_left
    rw [Nat.mul_assoc]
    exact (Nat.dvd_add_left (Nat.dvd_mul_left 5 s)).mp (by rwa [he])
  obtain ⟨a,rfl⟩ := hm
  have le := Nat.le_trans (Nat.le_mul_of_pos_left (5*a) pj)
    (Nat.le_mul_of_pos_left (3^j*(5*a)) pi)
  refine List.mem_flatMap.mpr ⟨a,List.mem_filter.mpr ⟨List.mem_range.mpr
    (by omega),decide_eq_true hz⟩,List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi',
    List.mem_flatMap.mpr ⟨j,List.mem_range.mpr hj',List.mem_map.mpr ?_⟩⟩⟩
  exact ⟨n+(10*(4200*3^k)+5)-2^i*(3^j*(5*a)),List.mem_range.mpr (by omega),by omega⟩

/-- Explicit finite bound. The rightmost count runs over centre indices
m in [0,N). The left side runs over actual heaps in the same range. -/
theorem count (hu : u = 1 ∨ u = 2) (k N : Nat) :
    tally (Extra u) N ≤ 10*(4200*3^k)+11 + 61*((2*N+30)/3^k+1) +
      factor k * tally (fun m => value u (5-u) (5*m) = 0) N := by
  let L := (List.range N).filter fun m => decide (value u (5-u) (5*m) = 0)
  let cover := List.range (10*(4200*3^k)+11) ++ exceptionalBand k N ++ cloud k L
  have sub : ((List.range N).filter fun n => decide (Extra u n)) ⊆ cover := by
    intro n hn
    obtain ⟨hn,hz⟩ := List.mem_filter.mp hn
    have h := List.mem_range.mp hn
    have e := of_decide_eq_true hz
    unfold cover
    rw [List.mem_append,List.mem_append]
    by_cases big : 10*(4200*3^k)+10 < n
    · by_cases high : ∀ y, n ≤ y+5*(4200*3^k)+5 → y ≤ n+5*(4200*3^k)+5 →
          5 ∣ y → 4200*3^k ≤ weight u (5-u) y
      · exact .inl (.inr (in_band h (near_power hu k (by omega) high e)))
      · right
        obtain ⟨y,bad⟩ := Classical.not_forall.mp high
        obtain ⟨lo,bad⟩ := Classical.not_imp.mp bad
        obtain ⟨hi,bad⟩ := Classical.not_imp.mp bad
        obtain ⟨hd,bad⟩ := Classical.not_imp.mp bad
        exact in_cloud hu h big y lo hi hd (Nat.lt_of_not_ge bad)
    · exact .inl (.inl (List.mem_range.mpr (by omega)))
  have bound := List.Nodup.length_le_of_subset (List.nodup_range.filter _) sub
  obtain ⟨band,cloudSize⟩ := sizes k N L
  unfold cover at bound
  rw [List.length_append,List.length_append,List.length_range,band,cloudSize] at bound
  exact bound

/-- A lower bound on the exceptional count gives one on the centre
count as soon as the prefix is large enough for the chosen scale. -/
theorem count_lower (hu : u = 1 ∨ u = 2) (C : Nat)
    (scale : 244*C ≤ 3^k)
    (large : 4*(C*(42000*3^k+72)+30) ≤ N)
    (many : N ≤ C*tally (Extra u) N) :
    N ≤ 4*C*factor k*tally (fun m => value u (5-u) (5*m) = 0) N := by
  let q := (2*N+30)/3^k
  have rare : 244*C*q ≤ 2*N+30 := by
    apply Nat.le_trans (Nat.mul_le_mul_right q scale)
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have bound := Nat.le_trans many (Nat.mul_le_mul_left C (count hu k N))
  have eq : 10*(4200*3^k)+11+61*((2*N+30)/3^k+1) =
      (42000*3^k+72)+61*q := by unfold q; omega
  rw [eq,Nat.mul_add,Nat.mul_add C, Nat.mul_left_comm C 61] at bound
  rw [Nat.mul_assoc 244] at rare
  rw [Nat.mul_assoc, Nat.mul_assoc]
  omega

/-- Positive lower density of exceptional zeros forces positive
lower density of the losing multiples of five. The converse follows
immediately by inclusion and a factor of five in the prefix length. -/
theorem centers_density (hu : u = 1 ∨ u = 2) (h : LowerDensity (Extra u)) :
    LowerDensity (fun m => value u (5-u) (5*m) = 0) := by
  obtain ⟨C,S,hc,many⟩ := h
  let k := 244*C
  have scale : 244*C ≤ 3^k := Nat.le_of_lt (Nat.lt_pow_self (by decide))
  have pos : 0 < factor k := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  refine ⟨4*C*factor k,S+4*(C*(42000*3^k+72)+30),Nat.mul_pos (by omega) pos,?_⟩
  intro N hn
  exact count_lower hu C scale (by omega) (many N (by omega))

theorem density_iff (hu : u = 1 ∨ u = 2) :
    LowerDensity (Extra u) ↔ LowerDensity (fun m => value u (5-u) (5*m) = 0) := by
  refine ⟨centers_density hu,?_⟩
  rintro ⟨C,S,hc,many⟩
  refine ⟨10*C,5*(S+1),by omega,?_⟩
  intro N hn
  let L := (List.range (N/5)).filter fun m => decide (value u (5-u) (5*m) = 0)
  have nd : (L.map (5*·)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp (R := (· ≠ ·)) _ (List.nodup_range.filter _)
    intro x y ne e
    change 5*x = 5*y at e
    exact ne (by omega)
  have sub : L.map (5*·) ⊆ (List.range N).filter fun n => decide (Extra u n) := by
    intro n h
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp h
    obtain ⟨hl,hz⟩ := List.mem_filter.mp hm
    have := List.mem_range.mp hl
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
      decide_eq_true ⟨of_decide_eq_true hz,by omega,by omega⟩⟩
  have le := nd.length_le_of_subset sub
  rw [List.length_map] at le
  have c : N/5 ≤ C*tally (Extra u) N :=
    Nat.le_trans (many (N/5) (by omega)) (Nat.mul_le_mul_left C le)
  rw [Nat.mul_assoc]
  omega

end IMark.GrowthMass
