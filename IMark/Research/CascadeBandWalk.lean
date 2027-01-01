import IMark.Research.CascadeBandCount

/-!
# Amplifying one exceptional zero inside a fixed multiplicative window

Choose the first permitted multiple of 3^k in the long full interval.
Follow the same residue in the quotient until the heap first exceeds
twice the starting heap. The phase cannot change between successive
samples, but division by two forces a different phase at the endpoint.
-/

namespace IMark.Long.Cascade.Band

open Rank Density PhaseDensity Change SlidingGrid

variable {u v M T B n m k x H t : Nat} {L : List Nat}

private theorem pick (n : Nat) (ht : t < H) :
    ∃ m, n ≤ m ∧ m < n+H ∧ m%H = t := by
  have p := Nat.div_add_mod n H
  have r := Nat.mod_lt n (by omega : 0 < H)
  by_cases e : n%H ≤ t
  · exact ⟨t+H*(n/H),by omega,by omega,by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]⟩
  exact ⟨t+H*(n/H+1),by rw [Nat.mul_succ]; omega,by rw [Nat.mul_succ]; omega,
    by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]⟩

private theorem representative (n : Nat) (pos : 0 < B) (ht : t < H) :
    ∃ m, n ≤ B*m ∧ B*m < n+B*H ∧ m%H = t := by
  let a := (n+B-1)/B
  have e := Nat.div_add_mod (n+B-1) B
  have b := Nat.mod_lt (n+B-1) pos
  have lo : n ≤ B*a := by unfold a; omega
  have hi : B*a < n+B := by unfold a; omega
  obtain ⟨m,left,right,res⟩ := pick a ht
  have l := Nat.mul_le_mul_left B left
  have r := Nat.mul_le_mul_left B (show m+1 ≤ a+H by omega)
  rw [Nat.mul_succ,Nat.mul_add] at r
  exact ⟨m,by omega,by omega,res⟩

private theorem first_past (h : B*m ≤ 2*n) (hp : 0 < B*H) :
    ∃ j, 2*n < B*(m+H*j) ∧ B*(m+H*j) ≤ 2*n+B*H := by
  have e := Nat.div_add_mod (2*n-B*m) (B*H)
  have r := Nat.mod_lt (2*n-B*m) hp
  refine ⟨(2*n-B*m)/(B*H)+1,?_,?_⟩ <;>
    rw [Nat.mul_add B m,← Nat.mul_assoc B H,Nat.mul_succ] <;> omega

def step (k : Nat) := k*(k*12)

def width (k : Nat) := 3^k*step k

theorem amplify (g : Star u v) (cov : Survey u v M T L) (hk : 0 < k)
    (start : M ≤ n) (far : 3^k*(6*width k+12) ≤ M) (room : 6*(2*n+width k)+12 ≤ T)
    (bad : ¬ Matching.Ideal u v n) (zero : value u v n = 0)
    (clear : ∀ y, n ≤ y → y < n+(width k+12) → y ∉ L) :
    k ≤ L.length := by
  apply Nat.le_of_not_lt
  intro few
  have pos : 0 < 3^k := Nat.pow_pos (by decide)
  have size : 0 < width k := Nat.mul_pos pos (Nat.mul_pos hk (Nat.mul_pos hk (by decide)))
  have bound := Nat.le_mul_of_pos_left (6*width k+12) pos
  have full (y) (lo : n ≤ y) (hi : y ≤ n+width k) : Full u v y :=
    cov.full (by omega) (by omega) (fun a l r => clear a (by omega) (by omega))
  have fixed (y) (lo : n ≤ y) (hi : y ≤ n+width k) :
      colour u v n%5 = colour u v y%5 :=
    constant g lo (fun x a b => full x a (by omega))
  have low : L.length*(k*12) < step k :=
    Nat.mul_lt_mul_of_pos_right few (Nat.mul_pos hk (by decide))
  obtain ⟨t,ht,line⟩ := Band.avoid cov low
  obtain ⟨m,lo,hi,res⟩ := representative n pos ht
  change 3^k*m < n+width k at hi
  obtain ⟨j,left,right⟩ := first_past (by omega : 3^k*m ≤ 2*n) size
  change 3^k*(m+step k*j) ≤ 2*n+width k at right
  have endpt (i) (le : i ≤ j) : 3^k*(m+step k*i) ≤ 2*n+width k := by
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ le) _)) right
  have band (i) (le : i ≤ j) : Clear u v k (m+step k*i) := by
    have big := Nat.mul_le_mul_left (3^k) (show m ≤ m+step k*i by omega)
    have last := endpt i le
    exact line _ (by rw [Nat.add_mul_mod_self_left,res]) (by omega) (by omega)
  have safe : 6*width k+12 ≤ m :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans far (Nat.le_trans start lo)) pos
  have walk (i) (le : i ≤ j) : colour u v n%5 = colour u v (3^k*(m+step k*i))%5 := by
    induction i with
    | zero => exact fixed (3^k*m) lo (by omega)
    | succ i ih =>
      have next := band (i+1) le
      have endp := endpt (i+1) le
      rw [Nat.mul_succ,← Nat.add_assoc] at next endp ⊢
      have big := Nat.mul_le_mul_left (3^k) (show m ≤ m+step k*i by omega)
      exact (ih (by omega)).trans (Band.unchanged g cov few (by omega) (by omega)
        (by unfold width at safe; omega) (band i (by omega)) next)
  have finish := (band j (Nat.le_refl _)).base hk
  have twice := project g (d := 2) (.inl rfl) finish
    (full (3^k*(m+step k*j)/2) (by omega) (by omega))
  have back := fixed (3^k*(m+step k*j)/2) (by omega) (by omega)
  rw [← walk _ (Nat.le_refl _),Nat.mul_mod,← back] at twice
  have off := exceptional g (full n (by omega) (by omega)) bad zero
  have tab : ∀ i : Fin 5, i.val = (2%5*i.val)%5 → i.val = 0 := by decide +kernel
  exact off (tab ⟨_,Nat.mod_lt _ (by decide)⟩ twice)

end IMark.Long.Cascade.Band
