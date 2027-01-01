import Std

/-!
# Two affine moves on residues

Modulo a number coprime to 18, each move is a permutation. Following
the second move by the inverse of the first translates by `y-x`.
If this difference generates the residues, every nonempty collection
closed under both moves contains every residue.
-/

namespace IMark.Long.ThirdAffine

variable {h x y : Nat} {P : Nat → Prop}

private theorem coprime2 (odd : h%2 = 1) : Nat.Coprime h 2 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec, odd]
  decide

private theorem coprime3 (unit : ¬3 ∣ h) : Nat.Coprime h 3 := by
  unfold Nat.Coprime
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have cases : h%3 = 1 ∨ h%3 = 2 := by omega
  rcases cases with e | e <;> rw [e] <;> decide

theorem coprime (odd : h%2 = 1) (unit : ¬3 ∣ h) : Nat.Coprime h 18 :=
  (coprime2 odd).mul_right ((coprime3 unit).pow_right 2)

theorem coprime12 (odd : h%2 = 1) (unit : ¬3 ∣ h) : Nat.Coprime h 12 :=
  ((coprime2 odd).pow_right 2).mul_right (coprime3 unit)

theorem generator (odd : h%2 = 1) (sum : x+y = 6*h) (lt : x < y)
    (cop : Nat.Coprime x y) : Nat.Coprime h (y-x) := by
  have hx : Nat.Coprime h x := by
    apply Nat.Coprime.coprime_dvd_left (show h ∣ x+y by rw [sum]; exact Nat.dvd_mul_left _ _)
    unfold Nat.Coprime
    rw [Nat.gcd_self_add_left]
    exact cop.symm
  unfold Nat.Coprime
  rw [show y-x = 6*h-2*x by omega, Nat.gcd_mul_right_sub_right (by omega)]
  exact (coprime2 odd).mul_right hx

/-- Among the first h terms, either a residue repeats or the target occurs. -/
private theorem repeat_or_hit (pos : 0 < h) (f : Nat → Nat) (t : Nat) :
    (∃ j, j < h ∧ ∃ i, i < j ∧ f i%h = f j%h) ∨ ∃ i, i < h ∧ f i%h = t%h := by
  by_cases dup : ∃ j, j < h ∧ ∃ i, i < j ∧ f i%h = f j%h
  · exact .inl dup
  right
  let values := (List.range h).map (fun i => f i%h)
  have nd : values.Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [values, List.getElem_map, List.getElem_range]
    simp only [values, List.length_map, List.length_range] at hj
    exact fun eq => dup ⟨j,hj,i,lt,eq⟩
  by_cases hit : t%h ∈ values
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp hit
    exact ⟨i,List.mem_range.mp hi,eq⟩
  have sub : t%h :: values ⊆ List.range h := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hm
    · exact List.mem_range.mpr (Nat.mod_lt _ pos)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact List.mem_range.mpr (Nat.mod_lt _ pos)
  have bound := (List.nodup_cons.mpr ⟨hit,nd⟩).length_le_of_subset sub
  simp [values] at bound
  exact False.elim (Nat.not_succ_le_self _ bound)

private theorem cancel {k i j a : Nat} (cop : Nat.Coprime h k)
    (eq : (a+k*i)%h = (a+k*j)%h) : i%h = j%h := by
  have diff (u v : Nat) (same : (a+k*u)%h = (a+k*v)%h) : h ∣ v-u := by
    obtain ⟨s,t,e⟩ := Nat.mod_eq_mod_iff.mp same
    apply cop.dvd_of_dvd_mul_left
    rw [Nat.mul_sub, show k*v-k*u = s*h-t*h by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_left _ _) (Nat.dvd_mul_left _ _)
  obtain ⟨s,hs⟩ := diff i j eq
  obtain ⟨t,ht⟩ := diff j i eq.symm
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨s,t,?_⟩
  rw [Nat.mul_comm s h, Nat.mul_comm t h]
  omega

private def walk (x n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => 18*(walk x n i+x)

/-- The left move can be undone by going forward around its finite orbit. -/
private theorem undo (pos : 0 < h) (cop : Nat.Coprime h 18)
    (res : ∀ m n, m%h = n%h → P m → P n)
    (left : ∀ n, P n → P (18*(n+x))) (n : Nat) (after : P (18*(n+x))) : P n := by
  have forward (i : Nat) : P (walk x n (i+1)) := by
    induction i with
    | zero => exact after
    | succ i ih => exact left _ ih
  have back (i j : Nat) (lt : i < j) (eq : walk x n i%h = walk x n j%h) : P n := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact res _ _ eq.symm (forward j)
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        apply ih j (by omega)
        apply cancel (a := 18*x) cop
        simpa only [walk, Nat.mul_add, Nat.add_comm] using eq
  rcases repeat_or_hit pos (fun i => walk x n (i+1)) n with ⟨j,_,i,lt,eq⟩ | ⟨i,_,eq⟩
  · exact back (i+1) (j+1) (by omega) eq
  exact res _ _ eq (forward i)

/-- A nonempty set of residues closed under both affine moves is full. -/
theorem all (pos : 0 < h) (lt : x < y) (cop : Nat.Coprime h 18)
    (gen : Nat.Coprime h (y-x)) (res : ∀ m n, m%h = n%h → P m → P n)
    (left : ∀ n, P n → P (18*(n+x))) (right : ∀ n, P n → P (18*(n+y)))
    (seed : ∃ n, P n) : ∀ n, P n := by
  have step (n : Nat) (p : P n) : P (n+(y-x)) := by
    apply undo pos cop res left
    rw [show n+(y-x)+x = n+y by omega]
    exact right n p
  obtain ⟨a,pa⟩ := seed
  have advance (i : Nat) : P (a+(y-x)*i) := by
    induction i with
    | zero => simpa using pa
    | succ i ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact step _ ih
  intro n
  rcases repeat_or_hit pos (fun i => a+(y-x)*i) n with ⟨j,jh,i,ij,eq⟩ | ⟨i,_,eq⟩
  · have same := cancel gen eq
    rw [Nat.mod_eq_of_lt (Nat.lt_trans ij jh), Nat.mod_eq_of_lt jh] at same
    omega
  exact res _ n eq (advance i)

end IMark.Long.ThirdAffine
