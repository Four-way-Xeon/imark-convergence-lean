import IMark.Research.PulseOpening
import IMark.Research.Sparse
import IMark.Research.TernaryPlay

/-!
# One bit at each vertex detects simultaneous copies of the opening

For subtractions 1 and 4, test for a loss seventeen heaps after
each vertex. For subtractions 2 and 3, test for a win seven heaps
before each vertex. Arbitrarily large passing squares are equivalent
to arbitrarily large squares of copies of every positive prefix.
They imply pointwise convergence.
-/

namespace IMark.Long.Pulse

open GrowthSquare Rank Tracks
open SmoothDrop (coeff)
open ScaleChange (offset)

variable {u v x i j N : Nat}

theorem mark14 (x : Nat) : Mark 1 x ↔ value 1 4 (x+17) = 0 := by
  change value 1 4 (x+30-13) = 0 ↔ _
  rw [show x+30-13 = x+17 by omega]

theorem mark23 (x : Nat) : Mark 2 x ↔ value 2 3 (x-7) ≠ 0 := Iff.rfl

private theorem translate (x i j r : Nat) :
    coeff r*place x i j = place x (r/8+i) (r%8+j) := by
  unfold coeff place
  rw [Nat.pow_add,Nat.pow_add]
  ac_rfl

/-- The first three discarded rows ensure that even an initial
vertex x=1 clears the lower threshold in the local test. -/
theorem seed_square (g : u = 1 ∨ u = 2) (hx : 0 < x)
    (all : Everywhere (Mark u) x (N+10)) :
    Everywhere (Seed u) (place x 7 7) N := by
  intro i j hi hj
  let y := place x (i+3) (j+3)
  have large : 100 ≤ y := by
    have eq : y = 216*place x i j := by
      change place x (i+3) (j+3) = _
      rw [up_two,up_two,up_two,up_three,up_three,up_three]
      omega
    have := pos hx i j
    omega
  have flag (r : Nat) (hr : eligible r) : Mark u (coeff r*y) := by
    unfold y
    rw [translate]
    unfold eligible at hr
    exact all _ _ (by omega) (by omega)
  have main := flag 36 (by decide)
  have ok : Test u y := fun r hr => ⟨fun _ => flag r hr,fun neg => (neg main).elim⟩
  have h := (local_test g large ok).1 main
  unfold Seed
  rw [move,show place x (i+7) (j+7) = coeff 36*y by
    unfold y; rw [translate]; congr 1 <;> omega]
  exact h

theorem seeds_of_mark (g : u = 1 ∨ u = 2) (h : Thick (Mark u)) : Thick (Seed u) := by
  intro N
  obtain ⟨x,hx,m⟩ := h (N+10)
  exact ⟨place x 7 7,pos hx 7 7,seed_square g hx m⟩

private theorem right (hx : 0 < x) (all : Everywhere (Seed 2) x (N+2))
    (hi : i < N) (hj : j < N) : Mark 2 (place (place x 2 2) i j) := by
  rw [move]
  let y := place x i j
  have box : Neighbours23.Patch true (place y 2 2) 2 := by
    refine ⟨pos (pos hx i j) _ _,?_,?_⟩
    · unfold place
      rw [← Nat.mul_pow]
      exact Nat.dvd_mul_right _ _
    intro a b ab
    rw [divide _ (by omega) (by omega),move]
    exact all _ _ (by omega) (by omega)
  have large : 36 ≤ place y 2 2 := Nat.le_of_dvd box.pos box.dvd
  have low := sub_v_ne (by decide : 0 < 3) (by omega) box.four
  rw [show place x (i+2) (j+2) = place y 2 2 by
    unfold y; rw [move]; congr 1 <;> omega,mark23]
  rwa [show place y 2 2-7 = place y 2 2-4-3 by omega]

theorem mark_of_seeds (g : u = 1 ∨ u = 2) (h : Thick (Seed u)) : Thick (Mark u) := by
  rcases g with rfl|rfl
  · apply (copies (.inl rfl) h 17).mono
    intro n e
    exact (mark14 n).mpr ((e 17 (by decide) (by decide)).mpr (by decide +kernel))
  intro N
  obtain ⟨x,hx,all⟩ := h (N+2)
  exact ⟨place x 2 2,pos hx _ _,fun _ _ hi hj => right hx all hi hj⟩

theorem mark_iff_seed (g : u = 1 ∨ u = 2) :
    Thick (Mark u) ↔ Thick (Seed u) := ⟨seeds_of_mark g,mark_of_seeds g⟩

theorem mark_iff_copies (g : u = 1 ∨ u = 2) :
    Thick (Mark u) ↔ ∀ L, Thick (Copy u L) := by
  refine ⟨fun h => copies g (seeds_of_mark g h),fun h => mark_of_seeds g ?_⟩
  apply (h 2).mono
  intro x e
  rcases g with rfl|rfl
  · exact (e 2 (by decide) (by decide)).mpr (by decide +kernel)
  exact (e 1 (by decide) (by decide)).mpr (by decide +kernel)

private def initial (u : Nat) :=
  if u = 1 then 0xa490a5294a4a10a5 else 0x0c606318c6230863

private theorem each_residue (g : Star u v) (x : Nat) :
    ∃ t, 1 ≤ t ∧ t < 64 ∧ 5 ∣ x+t ∧ Z u t := by
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  have hv : u < 5-u := by omega
  have known := Sparse.base_sound (u := u) (v := 5-u) (n := 64) (x := initial u)
    (by omega) hv (by rcases hu with rfl|rfl <;> decide +kernel)
  have table : ∀ r : Fin 5, ∃ t : Fin 64, 1 ≤ t.val ∧ 5 ∣ r.val+t.val ∧
      (initial u).testBit t.val = true := by rcases hu with rfl|rfl <;> decide +kernel
  obtain ⟨t,lo,hit,z⟩ := table ⟨x%5,by omega⟩
  change 5 ∣ x%5+t.val at hit
  refine ⟨t.val,lo,t.isLt,by omega,?_⟩
  have eq := (known t.val t.isLt).mp z
  simpa using eq

theorem pointwise (g : Star u v) (h : Thick (Mark u)) : Pointwise u v := by
  have hu : u = 1 ∨ u = 2 := by unfold Star at g; omega
  have hv : 5-u = v := by unfold Star at g; omega
  apply (Stars.pointwise_iff_five g).mpr
  intro N
  obtain ⟨x,hx,all⟩ := (mark_iff_copies hu).mp h 64 (N+1)
  let y := place x N 0
  have high : N < y := by
    have := Nat.lt_pow_self (a := 2) (n := N) (by decide)
    have := Nat.le_mul_of_pos_right (2^N) hx
    unfold y place
    rw [Nat.pow_zero,Nat.mul_one]
    omega
  obtain ⟨t,lo,hi,d,z⟩ := each_residue g y
  refine ⟨y+t,by omega,d,?_⟩
  have e := (all N 0 (by omega) (by omega) t lo (by omega)).mpr z
  unfold Z at e
  rwa [hv] at e

end IMark.Long.Pulse
