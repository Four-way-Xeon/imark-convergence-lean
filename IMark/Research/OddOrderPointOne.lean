import IMark.Research.OddOrderPointWalk

/-!
# Excluding the value one on even cells

An even unit cell congruent to two modulo four has a true third
of value one, so its prediction never equals one after updating.
An odd unit cell has a true third of value zero. If an even cell
is one, go back through an odd unit and then to an even cell of
value one. Two such steps preserve the even residue modulo four.
-/

namespace IMark.Long.OddOrder
open Tracks ThirdLayers
variable {A x y j a n m p : Nat} {f : Nat → Nat}

def cutoff (A x y j : Nat) := 3*ThirdLayers.start (A*x) (A*y) (j+1)

private theorem one_of_zeros {l : List Nat} (zero : 0 ∈ l) (no : 1 ∉ l) : mex l = 1 := by
  have p : mex l ≠ 0 := fun e => (mex_eq_zero_iff l).mp e zero
  have q : ¬1 < mex l := fun e => no (mem_of_lt_mex e)
  omega

namespace Pair

theorem prior_one_value (g : Pair A x y j) (large : cutoff A x y j ≤ n)
    (two : n%4=2) (unit : ¬3 ∣ n) : value (A*x) (A*y) (A*n/3) = 1 := by
  let t := A*n/3
  have l : ThirdLayers.start (A*x) (A*y) (j+1) ≤ t := by
    have := Nat.le_mul_of_pos_left n g.size
    unfold cutoff at large
    unfold t
    omega
  have e : Exact j t := g.below unit
  have d := Nat.dvd_mul_right_of_dvd g.third n
  have mod4 : t%4=2 := by
    have o := g.parity
    have r : A%4=1 ∨ A%4=3 := by omega
    have m : (A*n)%4=2 := by
      rw [Nat.mul_mod,two]
      rcases r with h|h <;> rw [h] <;> decide
    unfold t
    omega
  have dx : 3^(j+1) ∣ A*x := by rw [←g.power]; exact Nat.dvd_mul_right _ _
  have dy : 3^(j+1) ∣ A*y := by rw [←g.power]; exact Nat.dvd_mul_right _ _
  have z := layers g.same dx dy
  have pos := g.same.pos
  have lt := g.same.lt
  have odd := g.same.odd
  have eq := g.same.equal
  have := big (j := j) g.same
  rw [ThirdLayers.next] at l
  have left := (z _ (by omega) (e.sub dx (by omega))).1 (.inl ⟨g.even,by omega⟩)
  have right := (z _ (by omega) (e.sub dy (by omega))).1 (.inl ⟨g.even,by omega⟩)
  have half := (z _ (by omega) (e.half (by omega))).1 (.inl ⟨g.even,by omega⟩)
  have third (div : 3 ∣ t) : value (A*x) (A*y) (t/3) = 0 := by
    cases j with
    | zero => exact False.elim (e.2 div)
    | succ j =>
      have down := Nat.pow_dvd_pow 3 (show j+1 ≤ j+2 by omega)
      have old := layers g.same (Nat.dvd_trans down dx) (Nat.dvd_trans down dy)
      rw [ThirdLayers.next] at l
      have even := g.even
      exact (old _ (by omega) e.third.2).1 (.inr ⟨by omega,by omega,by omega⟩)
  change value _ _ t = 1
  rw [real_follows pos lt 0 t (by omega),left,right]
  apply one_of_zeros (by simp)
  intro hit
  simp only [List.mem_cons] at hit
  have h : 1 ∈ divValues (A*x) (A*y) t := by rcases hit with h|h|h <;> omega
  obtain ⟨i,div,w⟩ := List.mem_map.mp h
  obtain ⟨u,mem,_,_,dvd,rfl⟩ := mem_divisions.mp div
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact Nat.zero_ne_one (half.symm.trans w)
  exact Nat.zero_ne_one ((third dvd).symm.trans w)

def Late (A x y j a n : Nat) :=
  cutoff A x y j ≤ n ∧ a+A*y ≤ A*n

theorem no_even_unit (g : Pair A x y j) (hf : Follows (A*x) (A*y) a f)
    (late : Late A x y j a n) (two : n%4=2) (hit : f (A*n)=1) : 3 ∣ n := by
  apply Classical.byContradiction
  intro unit
  rw [hf _ late.2] at hit
  have div := Nat.dvd_mul_right_of_dvd g.third n
  have p := Nat.mul_pos g.size (show 0<n by omega)
  have z : 1 ∈ divValues (A*x) (A*y) (A*n) :=
    List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by decide,by decide,p,div,rfl⟩,
      g.prior_one_value late.1 two unit⟩
  have miss := mex_not_mem (f (A*n-A*y) :: f (A*n-A*x) :: divValues (A*x) (A*y) (A*n))
  rw [hit] at miss
  exact miss (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ z))

theorem odd_unit (g : Pair A x y j) (hf : Follows (A*x) (A*y) a f)
    (late : Late A x y j a n) (odd : ¬2 ∣ n) (unit : ¬3 ∣ n)
    (l : f (A*(n-x)) ≠ 1) (r : f (A*(n-y)) ≠ 1) : f (A*n) = 1 := by
  have p := Nat.mul_pos g.size (show 0<n by omega)
  have no : ¬2 ∣ A*n := fun d => odd (g.two.mp d)
  have yes := Nat.dvd_mul_right_of_dvd g.third n
  have hit := (g.prior n (by have := late.1;unfold cutoff at this;omega) unit).mpr odd
  rw [hf _ late.2,← Nat.mul_sub_left_distrib,← Nat.mul_sub_left_distrib]
  apply one_of_zeros
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨_,mem_divisions.mpr ⟨3,by decide,by decide,p,yes,rfl⟩,hit⟩))
  simp [divValues,divisions,p,no,yes,hit,Ne.symm l,Ne.symm r]

end Pair
end IMark.Long.OddOrder
