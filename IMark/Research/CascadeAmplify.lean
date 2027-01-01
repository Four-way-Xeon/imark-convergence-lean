import IMark.Research.CascadeCount

/-!
# A quadratic number of missing windows from one exceptional long strip

Assume fewer than k² defects in the prefix. Choose a residue modulo H
avoiding all defects on the k by k square of scales. Walk in that
residue from the strip to a point just past its double. Any phase
change on a step would cost one distinct defect at every scale.
Yet at the final point division by two forces a phase change.
-/

namespace IMark.Long.Cascade.Change

open Rank Density PhaseDensity SlidingGrid

variable {u v n m k x H T t : Nat} {L : List Nat}

private theorem disjoint {a b : Nat} (lt : a < b) (room : a*H+12 ≤ x) :
    a*(x+H)+12 ≤ b*x := by
  have e := Nat.mul_le_mul_right x (show a+1 ≤ b by omega)
  rw [Nat.succ_mul] at e
  rw [Nat.mul_add]
  omega

/-- A change consumes a separate unit of loss at each of the k²
integer scales. Distinct integer factors suffice for separation. -/
theorem unchanged (g : Star u v) (cov : Covers u v T L) (hk : 0 < k)
    (few : L.length < k*k) (room : 6^k*(x+H)+12 ≤ T) (far : 6^k*H+12 ≤ x)
    (one : Square u v x k) (two : Square u v (x+H) k) :
    colour u v x%5 = colour u v (x+H)%5 := by
  apply Classical.byContradiction
  intro diff
  apply Nat.not_le_of_lt few
  apply charge (P := fun i a => factor k i*x ≤ a ∧ a < factor k i*(x+H)+12)
  · intro i hi
    obtain ⟨a,b⟩ := coordinates hk hi
    have neq := distinct g a b one two diff
    apply Classical.byContradiction
    intro no
    apply neq
    have le := Nat.mul_le_mul_right (x+H) (factor_le hk hi)
    have lo := Nat.mul_le_mul_left (factor k i) (show x ≤ x+H by omega)
    change colour u v (factor k i*x)%5 = colour u v (factor k i*(x+H))%5
    apply constant g lo
    intro y start stop
    apply cov.full (by omega)
    exact fun z zp zq mem => no ⟨z,mem,by omega,by omega⟩
  intro i j ij hj a first second
  rcases Nat.lt_or_gt_of_ne (factor_ne (k := k) ij) with lt|lt
  · have e := Nat.mul_le_mul_right H (factor_le hk (by omega : i < k*k))
    have := disjoint lt (show factor k i*H+12 ≤ x by omega)
    omega
  have e := Nat.mul_le_mul_right H (factor_le hk hj)
  have := disjoint lt (show factor k j*H+12 ≤ x by omega)
  omega

private theorem representative (n : Nat) (ht : t < H) :
    ∃ m, n ≤ m ∧ m < n+H ∧ m%H = t := by
  have p := Nat.div_add_mod n H
  have r := Nat.mod_lt n (by omega : 0 < H)
  by_cases e : n%H ≤ t
  · exact ⟨t+H*(n/H),by omega,by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]⟩
  exact ⟨t+H*(n/H+1),by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega,
    by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]⟩

private theorem first_past (h : m ≤ 2*n) (hp : 0 < H) :
    ∃ j, 2*n < m+H*j ∧ m+H*j ≤ 2*n+H := by
  have e := Nat.div_add_mod (2*n-m) H
  have r := Nat.mod_lt (2*n-m) hp
  exact ⟨(2*n-m)/H+1,by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega⟩

def stride (k : Nat) := k*k*(k*k*12)

theorem stride_pos (hk : 0 < k) : 0 < stride k :=
  Nat.mul_pos (Nat.mul_pos hk hk) (Nat.mul_pos (Nat.mul_pos hk hk) (by decide))

/-- A single zero outside the ordinary residues is enough if its
following H+12 windows are all full, for H at least 12*k^4. -/
theorem amplify (g : Star u v) (cov : Covers u v T L) (hk : 0 < k)
    (size : stride k ≤ H) (far : 6^k*H+12 ≤ n) (room : 6^k*(2*n+H)+12 ≤ T)
    (bad : ¬ Matching.Ideal u v n) (z : value u v n = 0)
    (clear : ∀ y, n ≤ y → y < n+(H+12) → y ∉ L) :
    k*k ≤ L.length := by
  apply Nat.le_of_not_lt
  intro few
  have pos : 0 < H := Nat.lt_of_lt_of_le (stride_pos hk) size
  have minH := Nat.le_mul_of_pos_left H (Nat.pow_pos (n := k) (by decide : 0 < 6))
  have minT := Nat.le_mul_of_pos_left (2*n+H) (Nat.pow_pos (n := k) (by decide : 0 < 6))
  have full (y) (lo : n ≤ y) (hi : y ≤ n+H) : Full u v y :=
    cov.full (by omega) (fun a l r => clear a (by omega) (by omega))
  have fixed (y) (lo : n ≤ y) (hi : y ≤ n+H) :
      colour u v n%5 = colour u v y%5 :=
    constant g lo (fun x a b => full x a (by omega))
  have low : L.length*(k*k*12) < H := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right few (Nat.mul_pos (Nat.mul_pos hk hk) (by decide))) size
  obtain ⟨t,ht,line⟩ := avoid cov hk low
  obtain ⟨m,lo,hi,res⟩ := representative n ht
  obtain ⟨j,start,stop⟩ := first_past (by omega : m ≤ 2*n) pos
  have sq (i) (bound : i ≤ j) : Square u v (m+H*i) k := by
    have h := Nat.mul_le_mul_left H bound
    have le := Nat.mul_le_mul_left (6^k) (by omega : m+H*i ≤ 2*n+H)
    exact line _ (by rw [Nat.add_mul_mod_self_left,res]) (by omega)
  have walk (i) (bound : i ≤ j) : colour u v n%5 = colour u v (m+H*i)%5 := by
    induction i with
    | zero => exact fixed m lo (by omega)
    | succ i ih =>
      have next := sq (i+1) bound
      have h := Nat.mul_le_mul_left H bound
      rw [Nat.mul_succ,← Nat.add_assoc] at next ⊢
      rw [Nat.mul_succ] at h
      have le := Nat.mul_le_mul_left (6^k) (by omega : m+H*i+H ≤ 2*n+H)
      exact (ih (by omega)).trans (unchanged g cov hk few (by omega) (by omega)
        (sq i (by omega)) next)
  have finish : Full u v (m+H*j) := by
    simpa using sq j (Nat.le_refl _) 0 0 hk hk
  have twice := project g (d := 2) (.inl rfl) finish
    (full ((m+H*j)/2) (by omega) (by omega))
  have back := fixed ((m+H*j)/2) (by omega) (by omega)
  rw [← walk _ (Nat.le_refl _),Nat.mul_mod,← back] at twice
  have off := exceptional g (full n (by omega) (by omega)) bad z
  have tab : ∀ i : Fin 5, i.val = (2%5*i.val)%5 → i.val = 0 := by decide +kernel
  exact off (tab ⟨_,Nat.mod_lt _ (by decide)⟩ twice)

end IMark.Long.Cascade.Change
