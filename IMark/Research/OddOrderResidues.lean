import IMark.Research.OddOrderDilation

/-!
# From one high class to every class at a common scale

Work modulo h=(x+y)/6. Both images 6r+9x and 6r+9y of a high
class are high at the next scale. If the number of high classes
does not increase, the two images of the current set are identical.
Cancelling the factor six yields closure under addition of 3x.
For relatively prime steps this translation is transitive.
-/

namespace IMark.Long.OddOrder
variable {A x y j B h K n r s l u : Nat}

private noncomputable def bag (h : Nat) (P : Nat → Prop) : List Nat := by
  classical
  exact (List.range h).filter (fun n => decide (P n))

private theorem mem_bag (P : Nat → Prop) (i : Nat) :
    i ∈ bag h P ↔ i<h ∧ P i := by
  classical
  simp [bag]

private theorem unique (h : Nat) (P : Nat → Prop) : (bag h P).Nodup :=
  List.Pairwise.filter _ List.nodup_range

private theorem size (h : Nat) (P : Nat → Prop) : (bag h P).length ≤ h := by
  have sub : bag h P ⊆ List.range h := fun i hi =>
    List.mem_range.mpr ((mem_bag P i).mp hi).1
  simpa using (unique _ _).length_le_of_subset sub

private theorem fill {P : Nat → Prop} {d : Nat}
    (pos : 0<h) (cop : Nat.Coprime h d) (res : ∀ i k, i%h=k%h → P i → P k)
    (step : ∀ i, P i → P (i+d)) (seed : P r) : ∀ i, P i := by
  have all (k : Nat) : P (d*k+r) := by
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      rw [Nat.mul_succ,Nat.add_right_comm]
      exact step _ ih
  let f := fun k => (d*k+r)%h
  have nd : ((List.range h).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ List.nodup_range
    intro i k hi hk ne eq
    have e := Bound.cancel cop eq
    rw [Nat.mod_eq_of_lt (List.mem_range.mp hi),Nat.mod_eq_of_lt (List.mem_range.mp hk)] at e
    exact ne e
  intro i
  apply Classical.byContradiction
  intro no
  have fresh : i%h ∉ (List.range h).map f := by
    intro hit
    obtain ⟨k,_,eq⟩ := List.mem_map.mp hit
    exact no (res _ i eq (all k))
  have sub : i%h :: (List.range h).map f ⊆ List.range h := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl|m
    · exact List.mem_range.mpr (Nat.mod_lt _ pos)
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (Nat.mod_lt _ pos)
  have e := (List.nodup_cons.mpr ⟨fresh,nd⟩).length_le_of_subset sub
  simp only [List.length_cons,List.length_map] at e
  omega

namespace Bound
variable (b : Bound A x y j B h K)
include b

omit b in
private theorem expand {P Q : Nat → Prop} (pos : 0<h) (eq : x+y=6*h)
    (cop : Nat.Coprime h 6) (co : Nat.Coprime x y)
    (res : ∀ i k, i%h=k%h → P i → P k) (res' : ∀ i k, i%h=k%h → Q i → Q k)
    (left : ∀ i, P i → Q (6*i+9*x)) (right : ∀ i, P i → Q (6*i+9*y))
    (seed : P r) (maximal : (bag h Q).length ≤ (bag h P).length) : ∀ i, P i := by
  have hx : Nat.Coprime h x := by
    apply Nat.Coprime.coprime_dvd_left (show h ∣ x+y by rw [eq]; exact Nat.dvd_mul_left _ _)
    unfold Nat.Coprime
    rw [Nat.gcd_self_add_left]
    exact co.symm
  have gen := (Nat.Coprime.coprime_dvd_right (by decide : 3 ∣ 6) cop).mul_right hx
  apply fill pos gen res _ seed
  let f := fun k => (6*k+9*y)%h
  have nd : ((bag h P).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (unique h P)
    intro i k hi hk ne same
    have e := cancel cop same
    rw [Nat.mod_eq_of_lt ((mem_bag P i).mp hi).1,
      Nat.mod_eq_of_lt ((mem_bag P k).mp hk).1] at e
    exact ne e
  have image (i : Nat) (pi : P i) : f i ∈ bag h Q :=
    (mem_bag _ _).mpr ⟨Nat.mod_lt _ pos,res' _ _ (Nat.mod_mod _ _).symm (right i pi)⟩
  intro i pi
  have found : (6*i+9*x)%h ∈ (bag h P).map f := by
    apply Classical.byContradiction
    intro missing
    have sub : (6*i+9*x)%h :: (bag h P).map f ⊆ bag h Q := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact (mem_bag _ _).mpr
          ⟨Nat.mod_lt _ pos,res' _ _ (Nat.mod_mod _ _).symm (left i pi)⟩
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
      exact image k ((mem_bag _ _).mp hk).2
    have e := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset sub
    simp only [List.length_cons,List.length_map] at e
    omega
  obtain ⟨k,hk,e⟩ := List.mem_map.mp found
  apply res k (i+3*x) _ ((mem_bag P _).mp hk).2
  apply cancel (a := 0) cop
  rw [Nat.add_zero,Nat.add_zero]
  have lifted := Nat.add_mod_eq_add_mod_right (9*x) e
  unfold f at lifted
  rwa [show 6*k+9*y+9*x=6*k+54*h by omega,Nat.add_mul_mod_self_right,
    show 6*i+9*x+9*x=6*(i+3*x) by omega] at lifted

omit b in
/-- A nonempty invariant set for the two residue moves is the full set. -/
theorem invariant {P : Nat → Prop} (pos : 0<h) (eq : x+y=6*h)
    (cop : Nat.Coprime h 6) (co : Nat.Coprime x y)
    (res : ∀ i k, i%h=k%h → P i → P k)
    (left : ∀ i, P i → P (6*i+9*x)) (right : ∀ i, P i → P (6*i+9*y))
    (seed : P r) : ∀ i, P i :=
  expand pos eq cop co res res left right seed (Nat.le_refl _)

theorem all_classes (co : Nat.Coprime x y) :
    ∃ l u, Large B x y K l u ∧ ∀ r, Zone A x y h K l u r True := by
  let H := fun a e i => Zone A x y h K a e i True
  have same (a e i t : Nat) (eq : i%h=t%h) (hit : H a e i) : H a e t :=
    fun _ near row r => hit _ near row (r.trans eq.symm)
  apply Classical.byContradiction
  intro fail
  have grow (k : Nat) : ∃ l u r, Large B x y K l u ∧ H l u r ∧ k ≤ (bag h (H l u)).length := by
    induction k with
    | zero =>
      obtain ⟨a,e,i,p,q⟩ := b.seed
      exact ⟨a,e,i,p,q,Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨a,e,i,p,q,count⟩ := ih
      have l (n : Nat) (hit : H a e n) : H (6*a) (6*e) (6*n+9*x) := b.six p hit (.inl rfl)
      have r (n : Nat) (hit : H a e n) : H (6*a) (6*e) (6*n+9*y) := b.six p hit (.inr rfl)
      have strict : (bag h (H a e)).length < (bag h (H (6*a) (6*e))).length := by
        apply Nat.lt_of_not_ge
        intro bad
        exact fail ⟨a,e,p,expand b.facts.1 b.sum b.cop co (same a e) (same (6*a) (6*e)) l r q bad⟩
      exact ⟨_,_,_,by unfold Large at *;omega,l i q,by omega⟩
  obtain ⟨a,e,_,_,_,many⟩ := grow (h+1)
  have := size h (H a e)
  omega

end Bound
end IMark.Long.OddOrder
