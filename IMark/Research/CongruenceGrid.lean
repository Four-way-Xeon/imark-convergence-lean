import IMark.Research.CongruenceUnordered

/-!
# A square grid of convergent parameter pairs

In each complete block of length 1296, there are 144 possible
distinguished steps x. For each such x there are eleven possible
partners y per block. Sorting the pair loses no information since
9 divides y but not x.

With k = floor(N/1296), this gives 1584 k² distinct pairs below N.
The limiting lower proportion among 0 < u < v < N is 11/5832.
-/

namespace IMark.Long.Planes.Triple.Grid

variable {x y i j k : Nat}

private def first (i : Nat) := 18*(i/2)+12*(i%2)+3

private theorem base (i : Nat) : (first i)%2 = 1 ∧ 3 ∣ first i ∧ ¬9 ∣ first i := by
  unfold first
  omega

private def offset (x t : Nat) :=
  if t < 3 then (33*x)%432 + 432*t
  else if t < 6 then (129*x)%432 + 432*(t-3)
  else if t < 9 then (57*x)%432 + 432*(t-6)
  else (9*x)%648 + 648*(t-9)

private theorem offset_inj (odd : x%2 = 1) (du : 3 ∣ x) (unit : ¬9 ∣ x)
    (h : offset x i = offset x j) : i = j := by
  unfold offset at h
  repeat' split at h
  all_goals omega

private theorem offset_lt (x t : Nat) : offset x (t%11) < 1296 := by
  unfold offset
  repeat' split
  all_goals omega

private def second (x j : Nat) := 1296*(j/11) + offset x (j%11)

private theorem second_inj (odd : x%2 = 1) (du : 3 ∣ x) (unit : ¬9 ∣ x)
    (h : second x i = second x j) : i = j := by
  have := offset_lt x i
  have := offset_lt x j
  unfold second at h
  have := offset_inj odd du unit (show offset x (i%11) = offset x (j%11) by omega)
  omega

private theorem pair_ok (i j : Nat) : Side (first i) (second (first i) j) := by
  obtain ⟨odd,du,unit⟩ := base i
  refine ⟨odd,du,unit,?_⟩
  unfold admissible second offset
  repeat' split
  all_goals omega

private def sort (x y : Nat) : Nat × Nat := (min x y,max x y)

private theorem sort_inj (a : Side x y) (b : Side i j) (h : sort x y = sort i j) :
    x = i ∧ y = j := by
  have hx := a.2.2.1
  have hi := b.2.2.1
  have hy := a.facts.2.1
  have hj := b.facts.2.1
  have left : min x y = min i j := congrArg Prod.fst h
  have right : max x y = max i j := congrArg Prod.snd h
  omega

private def point (k i : Nat) : Nat × Nat :=
  let x := first (i/(11*k))
  sort x (second x (i%(11*k)))

private theorem point_inj (h : point k i = point k j) : i = j := by
  obtain ⟨a,b⟩ := sort_inj (pair_ok _ _) (pair_ok _ _) h
  have e : i/(11*k) = j/(11*k) := by unfold first at a; omega
  rw [← e] at b
  obtain ⟨od,du,unit⟩ := base (i/(11*k))
  have eq : i%(11*k) = j%(11*k) := second_inj od du unit b
  rw [← Nat.div_add_mod i (11*k),← Nat.div_add_mod j (11*k),eq,e]

private theorem point_ok (hi : i < (144*k)*(11*k)) :
    let p := point k i
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1296*k ∧ Pair p.1 p.2 := by
  have pos : 0 < 11*k := by
    apply Classical.byContradiction
    intro h
    rw [show 11*k = 0 by omega,Nat.mul_zero] at hi
    omega
  let x := first (i/(11*k))
  let y := second x (i%(11*k))
  have hl := (Nat.div_lt_iff_lt_mul pos).mpr hi
  have hr := Nat.mod_lt i pos
  have small : x < 1296*k := by unfold x first; omega
  have big : y < 1296*k := by
    have := offset_lt x (i%(11*k))
    unfold y second
    omega
  have h : Side x y := pair_ok _ _
  have a := h.1
  have e := h.2.2.1
  have b := h.facts.2
  have ne : x ≠ y := fun he => e (by rw [he]; exact b.1)
  change 0 < min x y ∧ min x y < max x y ∧ max x y < 1296*k ∧
    Pair (min x y) (max x y)
  refine ⟨by omega,by omega,by omega,?_⟩
  by_cases l : x ≤ y
  · rw [Nat.min_eq_left l,Nat.max_eq_right l]
    exact .inl h
  rw [Nat.min_eq_right (by omega : y ≤ x),Nat.max_eq_left (by omega : y ≤ x)]
  exact .inr h

def witnesses (k : Nat) := (List.range ((144*k)*(11*k))).map (point k)

theorem unique (k : Nat) : (witnesses k).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h (point_inj e)) List.nodup_range)

theorem size (k : Nat) : (witnesses k).length = 1584*(k*k) := by
  rw [witnesses,List.length_map,List.length_range]
  change _ = (144*11)*(k*k)
  ac_rfl

/-- Retain the arithmetic witness when combining disjoint families. -/
theorem side {p : Nat × Nat} (h : p ∈ witnesses k) : Pair p.1 p.2 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact (point_ok (List.mem_range.mp hi)).2.2.2

theorem correct {p : Nat × Nat} (h : p ∈ witnesses k) :
    0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1296*k ∧
      PaperBound p.1 p.2 (516*ThirdResidues.cutoff p.1 p.2) := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,v,m,side⟩ := point_ok (List.mem_range.mp hi)
  exact ⟨u,v,m,unrestricted u v side⟩

theorem many (N : Nat) :
    ∃ ps : List (Nat × Nat), ps.Nodup ∧ ps.length = 1584*((N/1296)*(N/1296)) ∧
      ∀ p ∈ ps, 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < N ∧
        PaperBound p.1 p.2 (516*ThirdResidues.cutoff p.1 p.2) := by
  refine ⟨witnesses (N/1296),unique _,size _,?_⟩
  intro p hp
  obtain ⟨a,b,c,ok⟩ := correct hp
  exact ⟨a,b,by omega,ok⟩

end IMark.Long.Planes.Triple.Grid
