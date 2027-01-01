import IMark.Research.PulseLeftMiss
import IMark.Research.ShiftCoverCount

/-!
# A quadratic density bound for wins at D*n-1

The two extra candidates are at 2*y and 3*y, where
y = 6*(2^a*3^b)*x-5. For x congruent to 5 modulo 6 the number y
is congruent to 1. After removing the factors of two and three,
these two possible forms of the source remain distinguishable.
-/

namespace IMark.Long.Pulse.LeftMiss

open GrowthSquare (place)
open ShiftCover (count)

variable {a b D x y r s t : Nat}

def Scale (D a b : Nat) :=
  6*D < 2^a ∧ 2^a ≤ 12*D ∧ 6*D < 3^b ∧ 3^b ≤ 18*D

theorem sizes (hd : 0 < D) : ∃ a b, Scale D a b := by
  obtain ⟨i,li,hi⟩ := GrowthWeight.next_power (by decide : 1 < 2) (by omega : 0 < 6*D)
  obtain ⟨j,lj,hj⟩ := GrowthWeight.next_power (by decide : 1 < 3) (by omega : 0 < 6*D)
  exact ⟨i,j,li,by omega,lj,by omega⟩

def cap (D : Nat) := 120932352*D^2

theorem Scale.limit (e : Scale D a b) : 2^(a+8)*3^(b+7) ≤ cap D := by
  rw [Nat.pow_add,Nat.pow_add]
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ e.2.1)
    (Nat.mul_le_mul_right _ e.2.2.2))
  apply Nat.le_of_eq
  unfold cap
  rw [Nat.pow_two,show 120932352 = 12*2^8*(18*3^7) by decide]
  ac_rfl

/-- The two shifted tests supplement one ordinary smooth rectangle. -/
theorem detect (hd : 0 < D) (hx : 41 ≤ x) (e : Scale D a b) :
    (∃ i j : Nat, i ≤ a+8 ∧ j ≤ b+7 ∧ Miss (D*place x i j)) ∨
      Miss (D*(2*shifted a b x)) ∨ Miss (D*(3*shifted a b x)) := by
  by_cases h : Filled (D*x) (a+8) (b+7)
  · exact .inr (force hd hx e.1 e.2.2.1 h)
  left
  apply Classical.byContradiction
  intro no
  apply h
  intro i j hi hj
  apply Classical.byContradiction
  intro bad
  refine no ⟨i,j,hi,hj,?_⟩
  rw [show D*place x i j = place (D*x) i j by unfold place; ac_rfl]
  exact bad

private def Shape (a b x y : Nat) :=
  ∃ t, (t = x ∨ t = shifted a b x) ∧ ∃ i j : Nat, y = t*(2^i*3^j)

private theorem shifted_le (a b x : Nat) : x ≤ shifted a b x := by
  have le := Nat.le_mul_of_pos_left x
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) (Nat.pow_pos (by decide : 0 < 3)) :
      0 < 2^a*3^b)
  unfold shifted
  rw [Nat.mul_assoc]
  omega

private theorem pick (hd : 0 < D) (hx : 41 ≤ x) (e : Scale D a b) :
    ∃ y, x ≤ y ∧ y ≤ cap D*x ∧ Miss (D*y) ∧ Shape a b x y := by
  have mx := Nat.mul_le_mul_right x e.limit
  have power : 18*(2^a*3^b) ≤ 2^(a+8)*3^(b+7) := by
    rw [Nat.pow_add,Nat.pow_add,show 2^a*2^8*(3^b*3^7) = 2^8*3^7*(2^a*3^b) by ac_rfl]
    exact Nat.mul_le_mul_right _ (by decide)
  have up : 3*shifted a b x ≤ cap D*x := by
    have z := Nat.le_trans (Nat.mul_le_mul_right x power) mx
    rw [Nat.mul_assoc 18] at z
    unfold shifted
    rw [Nat.mul_assoc 6]
    omega
  have lo := shifted_le a b x
  rcases detect hd hx e with ⟨i,j,hi,hj,z⟩|z|z
  · have q := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
      (Nat.pow_le_pow_right (by decide : 0 < 3) hj)
    exact ⟨place x i j,Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))),
      Nat.le_trans (Nat.mul_le_mul_right x q) mx,z,x,.inl rfl,i,j,Nat.mul_comm _ _⟩
  · exact ⟨_,by omega,by omega,z,_,.inr rfl,1,0,by simp [Nat.mul_comm]⟩
  exact ⟨_,by omega,up,z,_,.inr rfl,0,1,by simp [Nat.mul_comm]⟩

theorem interval (hd : 0 < D) (hx : 41 ≤ x) :
    ∃ y, x ≤ y ∧ y ≤ cap D*x ∧ Miss (D*y) := by
  obtain ⟨_,_,s⟩ := sizes hd
  obtain ⟨m,l,h,z,_⟩ := pick hd hx s
  exact ⟨m,l,h,z⟩

private def source (r : Nat) := 6*r+41

private theorem mod_six (a b r : Nat) : shifted a b (source r)%6 = 1 := by
  have lo := shifted_le a b (source r)
  unfold shifted source at *
  rw [Nat.mul_assoc] at lo ⊢
  omega

private theorem coprime (ht : t = source r ∨ t = shifted a b (source r)) (i j : Nat) :
    t.Coprime (2^i*3^j) := by
  have unit : t.Coprime 6 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec]
    rcases ht with rfl|rfl
    · rw [show source r%6 = 5 by unfold source; omega]
      decide
    rw [mod_six]
    decide
  have div : 2^i*3^j ∣ 6^(i+j) := by
    rw [show 6 = 2*3 by decide,Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  exact Nat.Coprime.coprime_dvd_right div (unit.pow_right _)

private theorem unique (left : Shape a b (source r) y) (right : Shape a b (source s) y) :
    r = s := by
  obtain ⟨m,hm,i,j,le⟩ := left
  obtain ⟨n,hn,k,l,ri⟩ := right
  have e : m = n := by
    apply Nat.dvd_antisymm
    · apply (coprime hm k l).dvd_of_dvd_mul_right
      rw [← ri,le]
      exact Nat.dvd_mul_right _ _
    apply (coprime hn i j).dvd_of_dvd_mul_right
    rw [← le,ri]
    exact Nat.dvd_mul_right _ _
  have ar := mod_six a b r
  have as' := mod_six a b s
  have hr := shifted_le a b (source r)
  have hs := shifted_le a b (source s)
  rcases hm with rfl|rfl <;> rcases hn with rfl|rfl
  · unfold source at e; omega
  · unfold source at e as'; omega
  · unfold source at e ar; omega
  have eq : 6*(2^a*3^b)*source r = 6*(2^a*3^b)*source s := by
    unfold shifted source at e hr hs
    unfold source
    omega
  have := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide)
    (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))) eq
  unfold source at this
  omega

theorem count_lower (hd : 0 < D) (N : Nat) :
    (N/cap D+1)/6-6 ≤ count Miss D N := by
  obtain ⟨a,b,e⟩ := sizes hd
  have all (r : Nat) := pick hd (x := source r) (by unfold source; omega) e
  obtain ⟨f,hf⟩ := Classical.skolem.mp all
  let L := (N/cap D+1)/6-6
  have nd : ((List.range L).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_map,List.getElem_range]
    intro eq
    exact Nat.ne_of_lt hij (unique (hf i).2.2.2 (eq.symm ▸ (hf j).2.2.2))
  have sub : (List.range L).map f ⊆
      (List.range (N+1)).filter (fun n => decide (0 < n ∧ Miss (D*n))) := by
    intro m hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have ix := List.mem_range.mp hr
    have le : source r ≤ N/cap D := by unfold L at ix; unfold source; omega
    have top := Nat.le_trans (hf r).2.1
      (Nat.le_trans (Nat.mul_le_mul_left (cap D) le) (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _))
    have lo := (hf r).1
    unfold source at lo
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨by omega,(hf r).2.2.1⟩⟩
  simpa only [count,L,List.length_map,List.length_range] using nd.length_le_of_subset sub

end IMark.Long.Pulse.LeftMiss
