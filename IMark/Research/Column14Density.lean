import IMark.Research.Column14
import IMark.Research.UniformMultiples

/-!
# A finite-prefix lower bound in each of the nine progressions

Each interval of R = (c-4)/5+1 consecutive indices contains d*m
where 1 ≤ d ≤ 3 and 5*m is losing, if c is a uniform bound. Write
Q for the group size. A winning sample p found at scale a then
recovers 3*d*m up to a bounded error by multiplying p+1 by 3*Q*d/a.
Equal multipliers are counted just once. The padding in the window
length absorbs both errors and prevents duplicate counts.
-/

namespace IMark.Long.Column14

open MultipleDensity (centre_window)

variable {h a d m c N : Nat}

/-- Distinct values of 3*group*d/a, with d = 1, 2 or 3. -/
def tags (h : Nat) : List Nat :=
  if h = 1 then [6,12,18,24,36,54,72,108,162]
  else if h = 19 then [18,36,54,72,108,144,162,216,324,486,648,1296,1944]
  else if h = 16 then [9,18,27,36,54,108,162]
  else if h = 24 ∨ h = 29 then [18,36,54,72,108,162,216,324]
  else [9,18,27,36,54]

def ratio (h : Nat) := group h / high h
def pad (h : Nat) := 6*group h-3+3*group h/low h
def span (h c : Nat) := (c-4)/5+1+pad h

def winners (h N : Nat) :=
  (List.range (N+1)).filter fun n => decide (value 1 4 (30*n+h) ≠ 0)

def count (h N : Nat) := (winners h N).length

private def images (h N : Nat) :=
  (winners h N).flatMap fun p => (tags h).map fun t => t*(p+1)

private theorem image_length (h N : Nat) :
    (images h N).length = (tags h).length * count h N := by
  simp only [images, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate_nat, count, Nat.mul_comm]

private theorem arithmetic (hh : h ∈ columns) :
    0 < group h ∧ 0 < ratio h ∧ ratio h * high h = group h ∧
    (scales h).all (fun a => [1,2,3].all fun d =>
      let t := 3*group h*d/a
      decide (t ∈ tags h ∧ t*a = 3*group h*d ∧ t+18*group h ≤ 3*pad h+9)) = true := by
  simp [columns] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

private theorem recover (hh : h ∈ columns) (hd : 1 ≤ d) (hu : d ≤ 3)
    (hm : 8*group h ≤ m) (hit : value 1 4 (5*m) = 0)
    (bound : m + group h ≤ ratio h*N) :
    ∃ y, y ∈ images h N ∧ 3*(d*m) ≤ y+(9*group h-9) ∧
       y+(9*group h-9) ≤ 3*(d*m)+3*pad h := by
  obtain ⟨hq,hr,scale,test⟩ := arithmetic hh
  obtain ⟨a,ha,j,hj,win⟩ := at_center hh hm hit
  have lim := scale_limits hh ha
  let q := m/group h
  let p := a*q+j-1
  have lo : 8 ≤ q := (Nat.le_div_iff_mul_le hq).mpr hm
  have fit : group h*q ≤ m := Nat.mul_div_le _ _
  have small : p ≤ N := by
    have hp : p ≤ high h*(q+1) := by
      have hb := Nat.mul_le_mul_right (q+1) lim.2.2
      rw [Nat.mul_add a,Nat.mul_one] at hb
      unfold p
      omega
    apply Nat.le_of_mul_le_mul_left _ hr
    apply Nat.le_trans (Nat.mul_le_mul_left _ hp)
    rw [← Nat.mul_assoc,scale,Nat.mul_add,Nat.mul_one]
    omega
  have member : p ∈ winners h N := List.mem_filter.mpr
    ⟨List.mem_range.mpr (by omega),decide_eq_true win⟩
  have ht := List.all_eq_true.mp test a ha
  have hd' : d ∈ [1,2,3] := by simp; omega
  let t := 3*group h*d/a
  have spec : t ∈ tags h ∧ t*a = 3*group h*d ∧ t+18*group h ≤ 3*pad h+9 :=
    of_decide_eq_true (List.all_eq_true.mp ht d hd')
  refine ⟨t*(p+1),List.mem_flatMap.mpr ⟨p,member,List.mem_map.mpr ⟨t,spec.1,rfl⟩⟩,?_⟩
  have pos := Nat.mul_pos (by omega : 0 < a) (by omega : 0 < q)
  have hi := Nat.mul_le_mul_left t hj
  rw [Nat.mul_add,Nat.mul_one,spec.2.1] at hi
  rw [show p+1 = a*q+j by unfold p; omega,Nat.mul_add,← Nat.mul_assoc t a,spec.2.1,
      show 3*group h*d*q = 3*d*(group h*q) by ac_rfl]
  have rem : m < group h*q+group h := by
    have := Nat.div_add_mod m (group h)
    have := Nat.mod_lt m hq
    unfold q
    omega
  rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl|rfl|rfl <;>
    simp only [Nat.mul_succ, Nat.mul_zero] at hi ⊢ <;> omega

private theorem interval (hh : h ∈ columns) (hc : PaperBound 1 4 c) (A : Nat)
    (lower : 24*group h-1 ≤ A)
    (upper : A+span h c+group h ≤ ratio h*N) :
    ∃ y, y ∈ images h N ∧ 3*A < y+(9*group h-9) ∧
        y+(9*group h-9) ≤ 3*(A+span h c) := by
  obtain ⟨m,d,_,hd,hu,lo,hi,hit⟩ :=
    centre_window (Or.inl ⟨rfl,rfl⟩ : Rank.Star 1 4) hc A
  have := Nat.mul_le_mul_right m hu
  have := Nat.le_mul_of_pos_left m hd
  unfold span at *
  obtain ⟨y,hy,l,u⟩ := recover (N := N) hh hd hu (by omega) hit (by omega)
  exact ⟨y,hy,by omega,by omega⟩

theorem density (hh : h ∈ columns) (hc : PaperBound 1 4 c) (N : Nat) :
    (ratio h*N+1-25*group h)/span h c ≤ (tags h).length * count h N := by
  let Q := span h c
  let L := (ratio h*N+1-25*group h)/Q
  let A := 24*group h-1
  have pos : 0 < Q := by unfold Q span; omega
  have pick (i : Nat) : ∃ y, i < L → y ∈ images h N ∧
      3*(A+i*Q) < y+(9*group h-9) ∧ y+(9*group h-9) ≤ 3*(A+(i+1)*Q) := by
    by_cases e : i < L
    · have fit : (i+1)*Q ≤ ratio h*N+1-25*group h := (Nat.le_div_iff_mul_le pos).mp e
      rw [Nat.succ_mul] at fit
      have bound : A+i*Q+span h c+group h ≤ ratio h*N := by
        have := (arithmetic hh).1
        change A+i*Q+Q+group h ≤ ratio h*N
        unfold A
        omega
      obtain ⟨y,hy,l,u⟩ := interval hh hc (A+i*Q) (by unfold A; omega) bound
      refine ⟨y,fun _ => ⟨hy,l,?_⟩⟩
      rwa [Nat.succ_mul i Q,← Nat.add_assoc]
    exact ⟨0,fun lt => False.elim (e lt)⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  let visits := (List.range L).map f
  have unique : visits.Nodup := by
    unfold visits
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj ij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    have upper := (hf i hi).2.2
    have lower := (hf j hj).2.1
    have apart := Nat.mul_le_mul_right Q (show i+1 ≤ j from ij)
    omega
  have sub : visits ⊆ images h N := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    exact (hf i (List.mem_range.mp hi)).1
  rw [← image_length]
  simpa only [visits,List.length_map,List.length_range] using unique.length_le_of_subset sub

def Thin (h : Nat) := ∀ L, ∃ N, L*(count h N+1) < N

theorem no_uniform_of_thin (hh : h ∈ columns) (thin : Thin h) :
    ¬ ∃ c, PaperBound 1 4 c := by
  rintro ⟨c,hc⟩
  let K := (tags h).length
  let Q := span h c
  obtain ⟨N,bad⟩ := thin (25*group h+Q*(K+1))
  let C := count h N
  have den : 0 < Q := by unfold Q span; omega
  have step : (ratio h*N+1-25*group h)/Q < K*C+1 := Nat.lt_succ_of_le (density hh hc N)
  have row := (Nat.div_lt_iff_lt_mul den).mp step
  rw [Nat.mul_comm _ Q] at row
  have mono := Nat.mul_le_mul_left Q (show K*C+1 ≤ (K+1)*(C+1) by
    rw [Nat.succ_mul,Nat.mul_succ]; omega)
  have := Nat.le_mul_of_pos_left N (arithmetic hh).2.1
  change (25*group h+Q*(K+1))*(C+1) < N at bad
  rw [Nat.add_mul,Nat.mul_succ (25*group h),Nat.mul_assoc Q] at bad
  omega

end IMark.Long.Column14
