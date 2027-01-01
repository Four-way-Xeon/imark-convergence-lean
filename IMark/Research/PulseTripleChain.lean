import IMark.Research.PulseTripleProof

/-!
# One ternary chain forces a whole smooth square

Given a ternary chain of length M, the doubled base at a height j
is forced whenever there are two levels on either side. Iterating
gives a wedge of width proportional to M. A chain of length 5N
therefore contains enough information for an N by N square.

The predicates on adjacent samples and on a doubled pair of
samples each give another one-dimensional test.
-/

namespace IMark.Long.Pulse.Left

open GrowthSquare
open ScaleChange (Rare)

def Run (P : Nat → Prop) (x N : Nat) := ∀ j, j < N → P (3^j*x)
def Chains (P : Nat → Prop) := ∀ N, ∃ x, 0 < x ∧ Run P (144*x) N
def Adjacent (m : Nat) := Rare 1 m ∧ Rare 1 (m+1)
def Paired (m : Nat) := Rare 1 m ∧ Rare 1 (2*m)

variable {P : Nat → Prop} {x n m i j k N : Nat}

theorem Run.shift (h : Run P x N) (hj : j+n ≤ N) : Run P (3^j*x) n := by
  intro k hk
  rw [← Nat.mul_assoc,← Nat.pow_add]
  exact h _ (by omega)

theorem double_chain (hx : 0 < x) (div : 48 ∣ x) (h : Run V x 5) :
    V (18*x) := by
  obtain ⟨n,rfl⟩ := div
  apply Triple.sound (s := Triple.double) (by decide) (by decide)
    Triple.doubleChecked (n := n) (by omega)
  refine ⟨by simp [Triple.double],by simp [Triple.double],?_⟩
  intro a ha
  simp [Triple.double] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  · exact h 3 (by decide)
  exact h 4 (by decide)

theorem adjacent_chain (hx : 0 < x) (div : 36 ∣ x) (h : Run Adjacent x 5) : V x := by
  obtain ⟨n,rfl⟩ := div
  have goal := Triple.sound (s := Triple.adjacent) (by decide) (by decide)
    Triple.adjacentChecked (n := n) (by omega)
  change Triple.Given Triple.adjacent (36*n) → V (1*(36*n)) at goal
  rw [Nat.one_mul] at goal
  apply goal
  refine ⟨?_,?_,by simp [Triple.adjacent]⟩
  · intro a ha
    simp [Triple.adjacent] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact (h 0 (by decide)).1
    · exact (h 1 (by decide)).1
    · exact (h 2 (by decide)).1
    exact (h 4 (by decide)).1
  intro a ha
  simp [Triple.adjacent] at ha
  rcases ha with rfl|rfl
  · exact (h 2 (by decide)).2
  exact (h 3 (by decide)).2

theorem paired_chain (hx : 0 < x) (div : 18 ∣ x) (h : Run Paired x 4) :
    V (2*x) := by
  obtain ⟨n,rfl⟩ := div
  apply Triple.sound (s := Triple.paired) (by decide) (by decide)
    Triple.pairedChecked (n := n) (by omega)
  refine ⟨?_,by simp [Triple.paired],by simp [Triple.paired]⟩
  intro a ha
  have two (i : Nat) (hi : i < 4) : Rare 1 (2*3^i*(18*n)) := by
    rw [Nat.mul_assoc]
    exact (h i hi).2
  simp [Triple.paired] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl
  · exact two 0 (by decide)
  · exact two 1 (by decide)
  · exact two 2 (by decide)
  · exact (h 3 (by decide)).1
  exact two 3 (by decide)

theorem cone (hx : 0 < x) (div : 48 ∣ x) (h : Run V x N)
    (lo : 2*i ≤ j) (hi : j+2*i < N) : V (place x i j) := by
  induction i generalizing j with
  | zero =>
    rw [place,Nat.pow_zero,Nat.one_mul]
    exact h j (by omega)
  | succ i ih =>
    have eq : place x (i+1) j = 18*place x i (j-2) := by
      have e := up_two x i (j-2+1+1)
      rw [up_three x i, up_three x i] at e
      rw [show j-2+1+1 = j by omega] at e
      omega
    rw [eq]
    apply double_chain (pos hx _ _) (Nat.dvd_mul_left_of_dvd div _)
    intro k hk
    rw [show 3^k*place x i (j-2) = place x i (j-2+k) by
      unfold place; rw [Nat.pow_add]; ac_rfl]
    exact ih (by omega) (by omega)

theorem square (hx : 0 < x) (div : 48 ∣ x) (h : Run V x (5*N)) :
    Everywhere V (place x 0 (2*N)) N := by
  intro i j hi hj
  rw [move]
  exact cone hx div h (by omega) (by omega)

theorem chains_of_thick (h : Thick P) : Chains P := by
  intro N
  obtain ⟨x,hx,all⟩ := h (N+5)
  refine ⟨x,hx,?_⟩
  intro j hj
  have e : 3^j*(144*x) = place x 4 (j+2) := by
    unfold place
    rw [Nat.pow_add,show 144 = 2^4*3^2 by decide]
    ac_rfl
  rw [e]
  exact all _ _ (by omega) (by omega)

theorem thick_iff_chains : Thick V ↔ Chains V := by
  refine ⟨chains_of_thick,?_⟩
  intro h N
  obtain ⟨x,hx,all⟩ := h (5*N)
  have high : 0 < 144*x := by omega
  exact ⟨_,pos high _ _,square high (by omega) all⟩

theorem chains_of_adjacent (h : Chains Adjacent) : Chains V := by
  intro N
  obtain ⟨x,hx,all⟩ := h (N+4)
  refine ⟨x,hx,?_⟩
  intro j hj
  exact adjacent_chain (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
    (Nat.dvd_mul_left_of_dvd (by omega : 36 ∣ 144*x) _) (all.shift (by omega))

theorem chains_of_paired (h : Chains Paired) : Chains V := by
  intro N
  obtain ⟨x,hx,all⟩ := h (N+3)
  refine ⟨2*x,by omega,?_⟩
  intro j hj
  rw [show 3^j*(144*(2*x)) = 2*(3^j*(144*x)) by ac_rfl]
  exact paired_chain (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))
    (Nat.dvd_mul_left_of_dvd (by omega : 18 ∣ 144*x) _) (all.shift (by omega))

end IMark.Long.Pulse.Left
