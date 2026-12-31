import IMark.Research.GrowthTen

/-!
# Maximal ten-heap counts on multiplicative squares

At the vertices x·2^i·3^j, examine only the number of zeros among
the first ten consecutive heaps. A square of side k+6 attaining
four everywhere gives a perfect floor-quotient array of depth k.
Conversely, a sufficiently large single weight gives such a square.
-/

namespace IMark.Long.GrowthSquare

open GrowthTen GrowthBox SlidingGrid Density
open Rank (Star)

variable {u v x i j k N : Nat}

def place (x i j : Nat) := 2^i*3^j*x

theorem pos (hx : 0 < x) (i j : Nat) : 0 < place x i j :=
  Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hx

theorem up_two (x i j : Nat) : place x (i+1) j = 2*place x i j := by
  unfold place
  rw [Nat.pow_succ]
  ac_rfl

theorem up_three (x i j : Nat) : place x i (j+1) = 3*place x i j := by
  unfold place
  rw [Nat.pow_succ]
  ac_rfl

theorem aligned (hx : 0 < x) (i j : Nat) :
    6 ∣ place x (i+1) (j+1) ∧ 6 ≤ place x (i+1) (j+1) := by
  rw [up_two,up_three]
  have := pos hx i j
  omega

/-- Side length is N. Indices run from 0 to N-1 on both axes. -/
def Perfect (u v x N : Nat) :=
  ∀ i j, i < N → j < N → count u v (place x i j) 10 = 4

def corner (f : Nat → Nat → Nat) (i j : Nat) : Triangle :=
  (f (i+1) (j+1),f i (j+1),f (i+1) j)

def tile (u v x : Nat) := corner (fun i j => code u v (place x i j) 10)

theorem tile_eq (u v x i j : Nat) :
    tile u v x i j = triangle u v (place x (i+1) (j+1)) := by
  unfold tile corner triangle
  rw [show place x (i+1) (j+1)/2 = place x i (j+1) by rw [up_two]; omega,
      show place x (i+1) (j+1)/3 = place x (i+1) j by rw [up_three]; omega]

theorem Perfect.mem (g : Star u v) (hx : 0 < x) (h : Perfect u v x N)
    (hi : i+1 < N) (hj : j+1 < N) : tile u v x i j ∈ triangles u v := by
  rw [tile_eq]
  apply triangle_mem g (aligned hx _ _).1 (aligned hx _ _).2 (h _ _ hi hj)
  · rw [up_two,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact h _ _ (by omega) hj
  · rw [up_three,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]
    exact h _ _ hi (by omega)

/-- Only seven different triangles are needed for the three squares. -/
theorem refine_tile {l : List Triangle} {f : Nat → Nat → Nat}
    (all : ∀ a b, i ≤ a → a ≤ i+2 → j ≤ b → b ≤ j+2 → corner f a b ∈ l) :
    corner f (i+1) (j+1) ∈ prune l := by
  rw [prune,List.mem_filter]
  refine ⟨all _ _ (by omega) (by omega) (by omega) (by omega),?_⟩
  simp only [interior,Bool.and_eq_true,List.any_eq_true,beq_iff_eq]
  refine ⟨⟨⟨corner f i (j+1),all _ _ (by omega) (by omega) (by omega) (by omega),rfl,
    corner f (i+1) j,all _ _ (by omega) (by omega) (by omega) (by omega),?_⟩,
    ⟨corner f (i+1+1) (j+1),all _ _ (by omega) (by omega) (by omega) (by omega),rfl,
    corner f (i+1+1) j,all _ _ (by omega) (by omega) (by omega) (by omega),?_⟩⟩,
    ⟨corner f (i+1) (j+1+1),all _ _ (by omega) (by omega) (by omega) (by omega),rfl,
    corner f i (j+1+1),all _ _ (by omega) (by omega) (by omega) (by omega),?_⟩⟩
  all_goals
    rw [square,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,beq_iff_eq]
    exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem Perfect.full (g : Star u v) (hx : 0 < x) (h : Perfect u v x N)
    (hi : i+5 < N) (hj : j+5 < N) : Full u v (place x (i+3) (j+3)) := by
  apply full_of_final g (aligned hx (i+2) (j+2)).1 (aligned hx (i+2) (j+2)).2
  rw [← tile_eq u v x (i+2) (j+2),← second g,← first g]
  apply refine_tile (i := i+1) (j := j+1)
  intro a b la ha lb hb
  have shift (f : Nat → Nat → Nat) : corner f (a-1+1) (b-1+1) = corner f a b := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a),Nat.sub_add_cancel (by omega : 1 ≤ b)]
  rw [← shift]
  apply refine_tile
  intro p q lp hp lq hq
  exact h.mem g hx (by omega) (by omega)

theorem divide (x : Nat) (hi : i ≤ k) (hj : j ≤ k) :
    place x k k / 2^i / 3^j = place x (k-i) (k-j) := by
  have eq : place x k k = 2^i*3^j*place x (k-i) (k-j) := by
    unfold place
    rw [show 2^i*3^j*(2^(k-i)*3^(k-j)*x) = 2^i*2^(k-i)*(3^j*3^(k-j))*x by ac_rfl,
      ← Nat.pow_add,← Nat.pow_add,Nat.add_sub_of_le hi,Nat.add_sub_of_le hj]
  rw [Nat.div_div_eq_div_mul,eq,Nat.mul_div_cancel_left _
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 3)))]

theorem Perfect.box (g : Star u v) (hx : 0 < x) (h : Perfect u v x (k+6)) :
    Box u v (place x (k+3) (k+3)) k := by
  intro i j ij
  rw [divide _ (by omega) (by omega),show k+3-i = k-i+3 by omega,
    show k+3-j = k-j+3 by omega]
  exact h.full g hx (by omega) (by omega)

theorem Perfect.weight (g : Star u v) (hx : 0 < x) (h : Perfect u v x (k+6)) :
    ∃ y, 2^k ≤ OffsetGrid.weight u v y := by
  obtain ⟨m,_,_,w⟩ := weight_of_box g (h.box g hx)
  exact ⟨m,w⟩

theorem ten_split (u v x : Nat) :
    count u v x 10 = window u v x + window u v (x+5) :=
  total_add (mark u v) x 5 5

theorem ten_max (g : Star u v) (x : Nat) : count u v x 10 ≤ 4 := by
  rw [ten_split]
  exact Nat.add_le_add (window_info g _).1 (window_info g _).1

theorem ten_of_full (h : Full u v x) : count u v x 10 = 4 := by
  have a := h 0 (by decide)
  rw [Nat.add_zero] at a
  rw [ten_split,a,h 5 (by decide)]

theorem perfect_of_box (box : Box u v (place x k k) (2*k)) : Perfect u v x (k+1) := by
  intro i j hi hj
  have full := box (k-i) (k-j) (by omega)
  rw [divide _ (by omega) (by omega),Nat.sub_sub_self (by omega : i ≤ k),
    Nat.sub_sub_self (by omega : j ≤ k)] at full
  exact ten_of_full full

theorem perfect_of_weight (g : Star u v)
    (high : 40000000*36^(2*k) ≤ OffsetGrid.weight u v x) :
    ∃ a, 0 < a ∧ place a k k < x ∧ Perfect u v a (k+1) := by
  obtain ⟨n,pos,lt,_,div,box⟩ := box_of_weight g high
  obtain ⟨a,eq⟩ := Nat.dvd_trans (Nat.pow_dvd_pow 6 (by omega : k ≤ 2*k)) div
  have pa : 0 < a := Nat.pos_of_ne_zero fun z => by rw [z,Nat.mul_zero] at eq; omega
  have he : n = place a k k := by unfold place; rw [← Nat.mul_pow]; exact eq
  rw [he] at box lt
  exact ⟨a,pa,lt,perfect_of_box box⟩

/-- Arbitrarily large squares with the maximal ten-heap count. -/
def Squares (u v : Nat) := ∀ k, ∃ x, 0 < x ∧ Perfect u v x k

theorem squares_iff (g : Star u v) : Squares u v ↔ OffsetGrid.Unbounded u v := by
  constructor
  · intro h k
    obtain ⟨x,hx,sq⟩ := h (k+6)
    obtain ⟨y,w⟩ := sq.weight g hx
    exact ⟨y,Nat.lt_of_lt_of_le (Nat.lt_pow_self (by decide)) w⟩
  · intro h k
    obtain ⟨x,w⟩ := h (40000000*36^(2*k))
    obtain ⟨a,ha,_,sq⟩ := perfect_of_weight g (Nat.le_of_lt w)
    exact ⟨a,ha,fun i j hi hj => sq i j (by omega) (by omega)⟩

theorem squares_iff_box (g : Star u v) : Squares u v ↔ GrowthBox.Deep u v := by
  rw [squares_iff g,GrowthBox.deep_iff g]

theorem consequences (g : Star u v) (h : Squares u v) :
    (¬ ∃ c, PaperBound u v c) ∧ (∀ W, W^2 ≤ 540^2 * Complexity.factorCount u v W) ∧
      ∀ b, 1 < b → ¬ Complexity.Automatic b (value u v) :=
  GrowthWeight.unbounded_consequences g ((squares_iff g).mp h)

end IMark.Long.GrowthSquare
