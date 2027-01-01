import IMark.Research.Neighbours23Pressure

/-!
# Reversing the direction when left neighbours avoid zero

Missing left hits at four positions in one row and one position in
the next row allow a right hit to propagate towards smaller centres. Under a common convergence bound, a sufficiently
wide left-free rectangle therefore copies any given initial segment.
-/

namespace IMark.Long.Neighbours23.Reverse

open GrowthSquare (place up_two up_three)
open MultipleDensity

variable {x y D m n i j a b r t L c : Nat}


theorem at_four (hd : 6 ∣ y) (hy : 11 ≤ y)
    (one : ¬ Z (y-1)) (two : ¬ Z (y-2)) (half : ¬ Z (y/2-1)) :
    Z (y-4) ∧ ¬ Z (y/2-2) := by
  have a := back hd (by omega : 1+3 ≤ y)
  have b := back hd (by omega : 2+3 ≤ y)
  have c := back hd (by omega : 3+3 ≤ y)
  have d := back hd (by omega : 4+3 ≤ y)
  simp at a b c d
  grind only

private theorem at_five (hd : 6 ∣ y) (hy : 11 ≤ y)
    (four : Z (y-4)) (parent : Z (y/2-4)) : Z (y-5) := by
  have a := back hd (by omega : 4+3 ≤ y)
  have b := back hd (by omega : 5+3 ≤ y)
  have c := back hd (by omega : 8+3 ≤ y)
  simp at a b c
  grind only

private theorem at_nine (hd : 6 ∣ y) (hy : 13 ≤ y)
    (four : Z (y-4)) (five : Z (y/2-5)) : ¬ Z (y/3-3) := by
  have a := back hd (by omega : 4+3 ≤ y)
  have b := back hd (by omega : 7+3 ≤ y)
  have c := back hd (by omega : 9+3 ≤ y)
  have d := back hd (by omega : 10+3 ≤ y)
  simp at a b c d
  grind only

/-- Right hits propagate to the half and the third. -/
theorem pull (hd : 72 ∣ y) (hy : 72 ≤ y)
    (one : ¬ Z (y-1)) (two : ¬ Z (y/2-1)) (four : ¬ Z (y/4-1))
    (eight : ¬ Z (y/8-1)) (three : ¬ Z (y/3-1)) (right : Z (y+1)) :
    Z (y/2+1) ∧ Z (y/3+1) := by
  have no : ¬ Z (y-2) := by
    rw [show y-2 = y+1-3 by omega]
    exact Tracks.sub_v_ne (by decide) (by omega) right
  suffices h : ¬ Z (y/2-2) ∧ ¬ Z (y/3-3) by
    constructor
    · apply Classical.byContradiction
      intro miss
      exact h.1 (GrowthLadder23.Quiet.left (by omega) (by omega) ⟨two,miss⟩).2
    apply Classical.byContradiction
    intro miss
    exact h.2 (GrowthLadder23.Quiet.left (by omega) (by omega) ⟨three,miss⟩).1
  obtain ⟨a,low⟩ := at_four (by omega : 6 ∣ y) (by omega) one no two
  obtain ⟨b,next⟩ := at_four (by omega : 6 ∣ y/2) (by omega) two low
    (by rwa [show y/2/2 = y/4 by omega])
  have c := at_four (by omega : 6 ∣ y/4) (by omega) four
    (by rwa [show y/4 = y/2/2 by omega]) (by rwa [show y/4/2 = y/8 by omega])
  have five := at_five (by omega : 6 ∣ y/2) (by omega) b
    (by rw [show y/2/2 = y/4 by omega]; exact c.1)
  exact ⟨low,at_nine (by omega) (by omega) a five⟩

open Pressure (Reach)

/-- A left-free part of the smooth orbit of x. -/
def Avoid (x m : Nat) := ∀ y, Reach x y m → ¬ Z (y-1)

theorem Avoid.local (h : Avoid x (m*144)) (reach : Reach x y m)
    (hy : 0 < y) (right : Z (144*y+1)) : Z (72*y+1) ∧ Z (48*y+1) := by
  have miss (p q : Nat) (small : 2^p*3^q ≤ 144) : ¬ Z (2^p*3^q*y-1) :=
    h _ (reach.trans (show Reach y (2^p*3^q*y) 144 from ⟨p,q,rfl,small⟩))
  have one : ¬ Z (144*y-1) := miss 4 2 (by decide)
  have two : ¬ Z (72*y-1) := miss 3 2 (by decide)
  have four : ¬ Z (36*y-1) := miss 2 2 (by decide)
  have eight : ¬ Z (18*y-1) := miss 1 2 (by decide)
  have three : ¬ Z (48*y-1) := miss 4 1 (by decide)
  have f := pull (y := 144*y) (by omega) (by omega)
  rw [show 144*y/2 = 72*y by omega,show 144*y/3 = 48*y by omega,
    show 144*y/4 = 36*y by omega,show 144*y/8 = 18*y by omega] at f
  exact f one two four eight three right

private theorem one : Z 1 := by decide +kernel

/-- The depth in the two directions can be chosen independently. -/
theorem Avoid.read (h : Avoid x (m*144)) (hx : 0 < x)
    (inside : 2^i*3^j ≤ m) (right : Z (144*place x i j+1))
    (pos : 0 < t) (hi : t < 2^i) (hj : t < 3^j) :
    Z (144*place x i j+t) ↔ Z t := by
  induction t using Nat.strongRecOn generalizing i j with
  | ind t ih =>
    have hp := GrowthSquare.pos hx i j
    have below := h.local (show Reach x (place x i j) m from ⟨i,j,rfl,inside⟩) hp right
    by_cases small : t < 4
    · rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl|rfl|rfl
      · exact iff_of_true right one
      · rw [show 144*place x i j+2 = 2*(72*place x i j+1) by omega]
        exact iff_of_false (fun z => Tracks.quotient_ne (.inl rfl) (by omega) z below.1)
          (fun z => Tracks.quotient_ne (.inl rfl) (by decide : 0 < 1) z one)
      rw [show 144*place x i j+3 = 144*place x i j+1+2 by omega]
      exact iff_of_false (Tracks.add_u_ne (by decide) right) (Tracks.add_u_ne (by decide) one)
    cases i with
    | zero => simp at hi; omega
    | succ i =>
      cases j with
      | zero => simp at hj; omega
      | succ j =>
        have e₂ : 72*place x (i+1) (j+1) = 144*place x i (j+1) := by rw [up_two]; omega
        have e₃ : 48*place x (i+1) (j+1) = 144*place x (i+1) j := by rw [up_three]; omega
        rw [e₂,e₃] at below
        have half := ih (t/2) (by omega) (i := i) (j := j+1)
          (by rw [Nat.pow_succ 2,Nat.mul_right_comm] at inside; omega) below.1 (by omega)
          (by rw [Nat.pow_succ] at hi; omega) (by omega)
        have third := ih (t/3) (by omega) (i := i+1) (j := j)
          (by rw [Nat.pow_succ 3,← Nat.mul_assoc] at inside; omega) below.2 (by omega)
          (by omega) (by rw [Nat.pow_succ] at hj; omega)
        let y := 144*place x (i+1) (j+1)
        change Z (y+t) ↔ Z t
        rw [zero_rule (by omega : 3 ≤ y+t),zero_rule (by omega : 3 ≤ t),
          show y+t-3 = y+(t-3) by omega,show y+t-2 = y+(t-2) by omega,
          ih (t-3) (by omega) inside right (by omega) (by omega) (by omega),
          ih (t-2) (by omega) inside right (by omega) (by omega) (by omega),
          show (y+t)/2 = 144*place x i (j+1)+t/2 by unfold y; omega,
          show (y+t)/3 = 144*place x (i+1) j+t/3 by unfold y; omega,
          half,third,show (2 ∣ y+t) = (2 ∣ t) by apply propext; unfold y; omega,
          show (3 ∣ y+t) = (3 ∣ t) by apply propext; unfold y; omega]

def limit (c L : Nat) := 2*(scale 3 c)^2 * (6*(L*L)) * 144

theorem limit_eq (c L : Nat) : limit c L = 1728*(scale 3 c)^2*L^2 := by
  unfold limit
  rw [Nat.pow_two L,show 1728 = 2*6*144 by decide]
  ac_rfl

private theorem right_of_centre (hd : 6 ∣ y) (hy : 6 ≤ y) (z : Z y)
    (left : ¬ Z (y-1)) : Z (y+1) := by
  apply Classical.byContradiction
  intro off
  have pair := GrowthLadder23.Quiet.left hy hd ⟨left,off⟩
  exact Tracks.sub_u_ne (by decide) (by omega) z pair.2

/-- Uniform convergence forces a copy of the initial word whenever
all the tested left neighbours are nonzero. -/
theorem Avoid.copy (h : Avoid x (limit c L)) (hc : PaperBound 2 3 c)
    (hx : 0 < x) (hl : 0 < L) :
    ∃ y, Reach x y (limit c L) ∧ Z y ∧ Same y 0 (L+1) := by
  obtain ⟨p,pl,pu⟩ := GrowthWeight.next_power (by decide : 1 < 2) hl
  obtain ⟨q,ql,qu⟩ := GrowthWeight.next_power (by decide : 1 < 3) hl
  obtain ⟨a,b,bound,cover⟩ := small_rectangle (by decide) (by decide) (by decide) hc
  obtain ⟨i,hi,j,hj,z⟩ := cover (144*place x p q) (by have := GrowthSquare.pos hx p q; omega)
  have eq : 144*place x p q*(2^i*3^j) = 144*place x (i+p) (j+q) := by
    unfold place
    rw [Nat.pow_add,Nat.pow_add]
    ac_rfl
  rw [eq] at z
  let m := 2*(scale 3 c)^2 * (6*(L*L))
  have room : 2^(i+p)*3^(j+q) ≤ m := by
    have d : 2^i*3^j ≤ 2*(scale 3 c)^2 := Nat.le_trans
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hi)
        (Nat.pow_le_pow_right (by decide) hj)) bound
    have e : 2^p*3^q ≤ 6*(L*L) := by
      rw [show 6*(L*L) = 2*L*(3*L) by rw [show 6 = 2*3 by decide]; ac_rfl]
      exact Nat.mul_le_mul pu qu
    rw [Nat.pow_add,Nat.pow_add,show 2^i*2^p*(3^j*3^q) = 2^i*3^j*(2^p*3^q) by ac_rfl]
    exact Nat.mul_le_mul d e
  have step : Reach x (place x (i+p) (j+q)) m := ⟨_,_,rfl,room⟩
  have anchor : Reach x (144*place x (i+p) (j+q)) (limit c L) :=
    step.trans ⟨4,2,rfl,by decide⟩
  have pos := GrowthSquare.pos hx (i+p) (j+q)
  have right := right_of_centre (by omega) (by omega) z (h _ anchor)
  refine ⟨_,anchor,z,?_⟩
  intro t ht le
  rw [Nat.zero_add]
  exact h.read hx room right ht
    (Nat.lt_of_lt_of_le (by omega : t < 2^p) (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.lt_of_lt_of_le (by omega : t < 3^q) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- A fixed translation by r is enough to find another left hit. -/
def LeftPair (D r n : Nat) := Z (D*n-1) ∨ Z (D*(n+r)-1)

instance : DecidablePred (LeftPair D r) := fun _ => by unfold LeftPair; infer_instance

theorem left_pair_cover (hc : PaperBound 2 3 c) (pos : 1 < D*r) (seed : Z (D*r-1)) :
    ShiftCover.Cover (LeftPair D r) (limit c (D*r-1)) := by
  intro n hn
  have hd : 0 < D := Nat.pos_of_mul_pos_right (by omega : 0 < D*r)
  by_cases h : Avoid (D*n) (limit c (D*r-1))
  · obtain ⟨y,⟨i,j,e,le⟩,_,same⟩ := h.copy hc (Nat.mul_pos hd hn) (by omega)
    refine ⟨i,j,le,.inr ?_⟩
    have z := (same (D*r-1) (by omega) (by omega)).mpr (by simpa using seed)
    rw [e,GrowthSquare.place,Nat.mul_left_comm (2^i*3^j)] at z
    rw [Nat.mul_add,Nat.add_sub_assoc (by omega : 1 ≤ D*r)]
    exact z
  apply Classical.byContradiction
  intro none
  apply h
  rintro _ ⟨i,j,rfl,le⟩ hit
  refine none ⟨i,j,le,.inl ?_⟩
  rw [Nat.mul_left_comm D]
  exact hit

private theorem charge (D r N : Nat) :
    ShiftCover.count (LeftPair D r) 1 (N-r) ≤
      2 * ShiftCover.count (fun y => Z (y-1)) D N := by
  let S := (List.range (N-r+1)).filter fun n => decide (0 < n ∧ LeftPair D r (1*n))
  let T := (List.range (N+1)).filter fun n => decide (0 < n ∧ Z (D*n-1))
  have nd : S.Nodup := List.filter_sublist.nodup List.nodup_range
  have sub : S ⊆ T ++ T.map (· - r) := by
    intro n hn
    obtain ⟨b,t⟩ := List.mem_filter.mp hn
    obtain ⟨p,h⟩ := of_decide_eq_true t
    rw [Nat.one_mul] at h
    have le := List.mem_range.mp b
    rw [List.mem_append]
    rcases h with z|z
    · exact .inl (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨p,z⟩⟩)
    exact .inr (List.mem_map.mpr ⟨n+r,List.mem_filter.mpr
      ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,z⟩⟩,by omega⟩)
  have up := nd.length_le_of_subset sub
  rw [List.length_append,List.length_map] at up
  change S.length ≤ 2*T.length
  omega

/-- A single positive losing heap of the form Dr-1 implies positive
lower density on the very same progression under uniform convergence. -/
theorem left_density (hc : PaperBound 2 3 c) (pos : 1 < D*r) (seed : Z (D*r-1)) (N : Nat) :
    (N-r) / (10368 * (scale 3 c)^2 * (D*r-1)^2) ≤
      ShiftCover.count (fun y => Z (y-1)) D N := by
  have up := Nat.le_trans ((left_pair_cover hc pos seed).count (by decide : 0 < 1) (N-r))
    (charge D r N)
  have le := Nat.div_le_div_right (c := 2) up
  have eq (a b : Nat) : 1728*a*b*3*2 = 10368*a*b := by
    rw [show 10368 = 1728*3*2 by decide]
    ac_rfl
  rw [Nat.div_div_eq_div_mul,limit_eq,Nat.mul_div_cancel_left _ (by decide : 0 < 2),eq] at le
  exact le

end IMark.Long.Neighbours23.Reverse
