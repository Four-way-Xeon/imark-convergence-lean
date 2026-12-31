import IMark.Research.PhaseScale

/-!
# Near powers for an arbitrary base and three

For b > 1 other than a power of three, normalize m+1 distinct
powers of three into one b-adic interval by multiplying each by
a suitable power of b. A collision in m integer bins produces
two smooth numbers with a prescribed small relative separation.
-/

namespace IMark.GrowthScale

variable {b i j x y : Nat}

def Smooth (b n : Nat) : Prop := ∃ i j : Nat, n = 3^i*b^j

theorem Smooth.mul {x y : Nat} (hx : Smooth b x) (hy : Smooth b y) : Smooth b (x*y) := by
  obtain ⟨i,j,rfl⟩ := hx
  obtain ⟨k,l,rfl⟩ := hy
  exact ⟨i+k,j+l,by rw [Nat.pow_add,Nat.pow_add]; ac_rfl⟩

private theorem divisor {n : Nat} (h : b ∣ 3^n) : ∃ k : Nat, b = 3^k := by
  induction n generalizing b with
  | zero => exact ⟨0,Nat.dvd_one.mp h⟩
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm] at h
    by_cases e : 3 ∣ b
    · obtain ⟨r,rfl⟩ := e
      obtain ⟨k,eq⟩ := ih (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 3) h)
      exact ⟨k+1,by rw [eq,Nat.pow_succ,Nat.mul_comm]⟩
    · have hc : Nat.Coprime b 3 := by
        unfold Nat.Coprime
        rw [Nat.gcd_comm,Nat.gcd_rec]
        rcases (show b%3 = 1 ∨ b%3 = 2 by omega) with f|f <;> rw [f] <;> decide
      exact ih (hc.dvd_of_dvd_mul_left h)

private theorem distinct (hb : 1 < b) (free : ¬ ∃ k : Nat, b = 3^k) (lt : i < j)
    (r s : Nat) : 3^i*b^r ≠ 3^j*b^s := by
  intro eq
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt lt
  rw [Nat.add_assoc,Nat.pow_add,Nat.mul_assoc] at eq
  have same := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 3)) eq
  have bigger : s < r := by
    have h : 1 < 3^(k+1) :=
      Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.zero_lt_succ _)
    have hi := Nat.mul_lt_mul_of_pos_right h (show 0 < b^s from Nat.pow_pos (by omega))
    apply (Nat.pow_lt_pow_iff_right hb).mp
    rw [same]
    simpa using hi
  have eq' : b^(r-s) = 3^(k+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < b^s from Nat.pow_pos (by omega))
    rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt bigger),same]
  have h : b ∣ b^(r-s) := by
    simpa using Nat.pow_dvd_pow b (show 1 ≤ r-s by omega)
  rw [eq'] at h
  exact free (divisor h)

private theorem normalize (hb : 1 < b) (hy : 0 < y) (le : y ≤ x) :
    ∃ r : Nat, x ≤ y*b^r ∧ y*b^r < b*x := by
  have pos : 0 < x := Nat.lt_of_lt_of_le hy le
  have top : x ≤ y*b^x :=
    Nat.le_trans (Nat.le_of_lt (Nat.lt_pow_self hb)) (Nat.le_mul_of_pos_left _ hy)
  suffices go : ∀ k : Nat, x ≤ y*b^k → ∃ r : Nat, x ≤ y*b^r ∧ y*b^r < b*x from go x top
  intro k
  induction k with
  | zero =>
    intro h
    have e := Nat.mul_lt_mul_of_pos_right hb pos
    exact ⟨0,h,by simp only [Nat.pow_zero,Nat.mul_one] at *; omega⟩
  | succ k ih =>
    intro h
    by_cases e : x ≤ y*b^k
    · exact ih e
    refine ⟨k+1,h,?_⟩
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_comm b x]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge e) (by omega)

private theorem collision (m : Nat) (f : Nat → Nat) (h : ∀ i ≤ m, f i < m) :
    ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  apply Classical.byContradiction
  intro bad
  have nd : ((List.range (m+1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    exact fun e => bad ⟨i,j,hij,by omega,e⟩
  have sub : (List.range (m+1)).map f ⊆ List.range m := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i (by have := List.mem_range.mp hi; omega))
  have := nd.length_le_of_subset sub
  simp at this
  omega

theorem close (hb : 1 < b) (free : ¬ ∃ k : Nat, b = 3^k) (M : Nat) (hm : 0 < M) :
    ∃ x y : Nat, 0 < x ∧ Smooth b x ∧ Smooth b y ∧ x < y ∧ M*y < (M+1)*x := by
  let m := M*b
  let lo := 3^m
  have pos : 0 < lo := Nat.pow_pos (by decide)
  have ex (i : Nat) : ∃ r : Nat, i ≤ m → lo ≤ 3^i*b^r ∧ 3^i*b^r < b*lo := by
    by_cases hi : i ≤ m
    · obtain ⟨r,hr⟩ := normalize hb (Nat.pow_pos (by decide : 0 < 3))
        (Nat.pow_le_pow_right (by decide : 0 < 3) hi)
      exact ⟨r,fun _ => hr⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  obtain ⟨r,h⟩ := Classical.skolem.mp ex
  let x := fun i => 3^i*b^(r i)
  let f := fun i => M*x i/lo
  have bound (i : Nat) (hi : i ≤ m) : f i < m := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    unfold m
    rw [Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (h i hi).2 hm
  obtain ⟨i,j,ij,hj,same⟩ := collision m f bound
  have hi : i ≤ m := by omega
  have ratio {u v} (hu : u ≤ m) (eq : f u = f v) : M*x v < (M+1)*x u := by
    have high : M*x v < (f v+1)*lo :=
      (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
    have low : f u*lo ≤ M*x u := Nat.div_mul_le_self _ _
    have base : lo ≤ x u := (h u hu).1
    rw [← eq,Nat.succ_mul] at high
    rw [Nat.succ_mul]
    omega
  have smooth (n : Nat) : Smooth b (x n) := ⟨n,r n,rfl⟩
  rcases Nat.lt_or_gt_of_ne (distinct hb free ij (r i) (r j)) with e|e
  · exact ⟨x i,x j,Nat.lt_of_lt_of_le pos (h i hi).1,smooth i,smooth j,e,ratio hi same⟩
  · exact ⟨x j,x i,Nat.lt_of_lt_of_le pos (h j hj).1,smooth j,smooth i,e,ratio hj same.symm⟩

end IMark.GrowthScale
