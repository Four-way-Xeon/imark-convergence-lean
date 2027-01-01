import IMark.Research.ThirdAffine

/-!
# Closure without coprimality of the two steps

The two moves with multiplier 18 give translation by twice a step.
The modulus is odd, so translation by a single step follows too.
Removing the translations leaves the multipliers 18 and 162, whose
identity `18 * 18 = 162 * 2` gives invariance under doubling.
-/

namespace IMark.Long.ThirdAffine

variable {h x y k : Nat} {P : Nat → Prop}

private theorem cancel_move (cop : Nat.Coprime h k) {i j : Nat}
    (eq : (k*(i+x))%h = (k*(j+x))%h) : i%h = j%h := by
  have diff {u v : Nat} (same : (k*(u+x))%h = (k*(v+x))%h) : h ∣ u-v := by
    have dv := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
    rw [← Nat.mul_sub, Nat.add_sub_add_right] at dv
    exact cop.dvd_of_dvd_mul_left dv
  obtain ⟨r,hr⟩ := diff eq
  obtain ⟨s,hs⟩ := diff eq.symm
  refine Nat.mod_eq_mod_iff.mpr ⟨s,r,?_⟩
  rw [Nat.mul_comm s h, Nat.mul_comm r h]
  omega

/-- A backward implication for a permutation of finitely many residues
is an equivalence. Its restriction to the complement is an injection. -/
private theorem move_iff (pos : 0 < h) (cop : Nat.Coprime h k)
    (res : ∀ m n, m%h = n%h → P m → P n)
    (back : ∀ n, P (k*(n+x)) → P n) (n : Nat) : P (k*(n+x)) ↔ P n := by
  classical
  refine ⟨back n, fun pn => Classical.byContradiction fun bad => ?_⟩
  let holes := (List.range h).filter (fun i => decide (¬P i))
  let f := fun i => (k*(i+x))%h
  have mem (i : Nat) : i ∈ holes ↔ i < h ∧ ¬P i := by simp [holes]
  have nd : (holes.map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    have distinct : holes.Nodup := List.Pairwise.filter _ List.nodup_range
    apply List.Pairwise.imp_of_mem _ distinct
    intro i j hi hj ne same
    have eq := cancel_move cop (x := x) (i := i) (j := j) same
    rw [Nat.mod_eq_of_lt ((mem i).mp hi).1, Nat.mod_eq_of_lt ((mem j).mp hj).1] at eq
    exact ne eq
  have new : f n ∉ holes.map f := by
    intro hit
    obtain ⟨i,hi,eq⟩ := List.mem_map.mp hit
    exact ((mem i).mp hi).2 (res n i (cancel_move cop (x := x) eq.symm) pn)
  have image (i : Nat) (miss : ¬P (k*(i+x))) : f i ∈ holes :=
    (mem _).mpr ⟨Nat.mod_lt _ pos,fun p => miss (res _ _ (Nat.mod_mod _ _) p)⟩
  have sub : f n :: holes.map f ⊆ holes := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hm
    · exact image n bad
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    exact image i (fun p => ((mem i).mp hi).2 (back i p))
  have bound := (List.nodup_cons.mpr ⟨new,nd⟩).length_le_of_subset sub
  simp only [List.length_cons, List.length_map] at bound
  exact Nat.not_succ_le_self _ bound

/-- The steps need not generate the entire residue group. Every closed
set is invariant under both translations and under doubling. -/
theorem closed (pos : 0 < h) (odd : h%2 = 1) (unit : ¬3 ∣ h)
    (sum : x+y = 6*h) (lt : x < y)
    (res : ∀ m n, m%h = n%h → P m → P n)
    (left : ∀ n, P (18*(n+x)) → P n) (right : ∀ n, P (18*(n+y)) → P n)
    (more : ∀ n, P (162*(n+x)) → P n) :
    (∀ n, P (n+x) ↔ P n) ∧ (∀ n, P (n+y) ↔ P n) ∧ (∀ n, P (2*n) ↔ P n) := by
  have period (n i : Nat) : P (n+i*h) ↔ P n := by
    have eq : (n+i*h)%h = n%h := Nat.add_mul_mod_self_right _ _ _
    exact ⟨res _ _ eq,res _ _ eq.symm⟩
  have cop := coprime odd unit
  have l := move_iff pos cop res left
  have r := move_iff pos cop res right
  have delta (n : Nat) : P (n+(y-x)) ↔ P n := by
    rw [← l (n+(y-x)), show n+(y-x)+x = n+y by omega, r]
  have twice (n : Nat) : P (n+2*x) ↔ P n := by
    rw [← delta (n+2*x), show n+2*x+(y-x) = n+6*h by omega, period]
  have steps (n i : Nat) : P (n+i*(2*x)) ↔ P n := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_mul, ← Nat.add_assoc, twice, ih]
  have tx (n : Nat) : P (n+x) ↔ P n := by
    have eq := steps n (h/2+1)
    rw [← Nat.mul_assoc, show (h/2+1)*2 = h+1 by omega, Nat.add_mul, Nat.one_mul,
      ← Nat.add_assoc, Nat.add_right_comm, Nat.mul_comm h x, period] at eq
    exact eq
  have ty (n : Nat) : P (n+y) ↔ P n := by
    rw [← tx (n+y), show n+y+x = n+6*h by omega, period]
  have scale {k : Nat} (move : ∀ n, P (k*(n+x)) ↔ P n) (n : Nat) :
      P (k*n) ↔ P n := by
    have eq := move (n+y)
    rw [show n+y+x = n+6*h by omega, Nat.mul_add, ← Nat.mul_assoc k 6 h,
      period, ty] at eq
    exact eq
  have cop9 := Nat.Coprime.coprime_dvd_right (by decide : 9 ∣ 18) cop
  have wide := move_iff pos (show Nat.Coprime h 162 from cop.mul_right cop9) res more
  refine ⟨tx,ty,fun n => ?_⟩
  rw [← scale wide (2*n), show 162*(2*n) = 18*(18*n) by omega, scale l, scale l]

end IMark.Long.ThirdAffine
