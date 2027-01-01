import IMark.Research.PulseReach

/-!
# Unconditional positive lower density along each step prime to five

For a source 6r+1, smooth witnesses uniquely determine their source.
They cannot be five modulo six. The additional affine witness is
always five modulo six and also determines its source. Consequently
one can count all chosen witnesses without a multiplicity loss.
-/

namespace IMark.Long.Pulse

instance (u : Nat) : DecidablePred (Probe u) := fun n => by unfold Probe; infer_instance

namespace Reach

open Rank ShiftCover

variable {u v D x y r s a b : Nat}

private def source (r : Nat) := 6*r+1

private def Shape (u D x y : Nat) :=
  (∃ i j : Nat, y = x*(2^i*3^j)) ∨ y = jump u D*x+shift D

private theorem pick (g : Star u v) (hd : ¬ 5 ∣ D) (hx : 0 < x) :
    ∃ y, 0 < y ∧ y ≤ limit u D*x ∧ Probe u (D*y) ∧ Shape u D x y := by
  rcases either g hd hx with ⟨i,j,_,_,le,seen⟩|affine
  · have pos : 0 < 2^i*3^j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    exact ⟨_,Nat.mul_pos pos hx,Nat.mul_le_mul_right x le,seen,.inl ⟨i,j,Nat.mul_comm _ _⟩⟩
  have bound := powers (D := D) g
  have le := Nat.mul_le_mul_right x bound.2.1
  rw [Nat.add_mul] at le
  have step := (shift_info hd).2.1
  have pos := Nat.mul_pos bound.1 hx
  exact ⟨jump u D*x+shift D,by omega,by omega,.inl affine,.inr rfl⟩

private theorem cancel (r i j : Nat) : (source r).Coprime (2^i*3^j) := by
  have unit : (source r).Coprime 6 := by
    unfold Nat.Coprime
    rw [Nat.gcd_comm,Nat.gcd_rec,show source r%6 = 1 by unfold source; omega]
    decide
  have div : 2^i*3^j ∣ 6^(i+j) := by
    rw [show 6 = 2*3 by decide,Nat.mul_pow]
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow _ (by omega)) (Nat.pow_dvd_pow _ (by omega))
  exact Nat.Coprime.coprime_dvd_right div (unit.pow_right _)

private theorem not_five (r i j : Nat) : (source r*(2^i*3^j))%6 ≠ 5 := by
  cases i with
  | succ k =>
    rw [Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm (source r) 2]
    omega
  | zero =>
    rw [Nat.pow_zero,Nat.one_mul]
    cases j with
    | succ k =>
      rw [Nat.pow_succ',Nat.mul_left_comm (source r) 3]
      omega
    | zero => rw [Nat.pow_zero,Nat.mul_one]; unfold source; omega

private theorem five (g : Star u v) (hd : ¬ 5 ∣ D) (x : Nat) :
    (jump u D*x+shift D)%6 = 5 := by
  have div := Nat.dvd_mul_right_of_dvd (powers (D := D) g).2.2 x
  have residue := (shift_info hd).2.2.1
  omega

private theorem unique (g : Star u v) (hd : ¬ 5 ∣ D)
    (left : Shape u D (source r) y) (right : Shape u D (source s) y) : r = s := by
  rcases left with ⟨i,j,le⟩|le <;> rcases right with ⟨k,l,ri⟩|ri
  · have a : source r ∣ source s := by
      apply (cancel r k l).dvd_of_dvd_mul_right
      rw [← ri,le]
      exact Nat.dvd_mul_right _ _
    have b : source s ∣ source r := by
      apply (cancel s i j).dvd_of_dvd_mul_right
      rw [← le,ri]
      exact Nat.dvd_mul_right _ _
    have := Nat.dvd_antisymm a b
    unfold source at this
    omega
  · exact (not_five r i j (by rw [← le,ri]; exact five g hd _)).elim
  · exact (not_five s k l (by rw [← ri,le]; exact five g hd _)).elim
  have eq := Nat.eq_of_mul_eq_mul_left (powers (D := D) g).1
    (Nat.add_right_cancel (le.symm.trans ri))
  unfold source at eq
  omega

theorem count_lower (g : Star u v) (hd : ¬ 5 ∣ D) (N : Nat) :
    (N/limit u D+5)/6 ≤ count (Probe u) D N := by
  have all (r : Nat) := pick g hd (x := source r) (by unfold source; omega)
  obtain ⟨f,hf⟩ := Classical.skolem.mp all
  let L := (N/limit u D+5)/6
  have nd : ((List.range L).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j _ _ hij
    simp only [List.getElem_map,List.getElem_range]
    intro eq
    exact Nat.ne_of_lt hij (unique g hd (hf i).2.2.2 (eq.symm ▸ (hf j).2.2.2))
  have sub : (List.range L).map f ⊆
      (List.range (N+1)).filter (fun n => decide (0 < n ∧ Probe u (D*n))) := by
    intro m hm
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    have ix := List.mem_range.mp hr
    have le : source r ≤ N/limit u D := by unfold L at ix; unfold source; omega
    have top := Nat.le_trans (hf r).2.1
      (Nat.le_trans (Nat.mul_le_mul_left (limit u D) le) (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _))
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true ⟨(hf r).1,(hf r).2.2.1⟩⟩
  simpa only [count,L,List.length_map,List.length_range] using nd.length_le_of_subset sub

theorem density (g : Star u v) (hd : ¬ 5 ∣ D) (N : Nat) :
    N/(limit u D*6) ≤ count (Probe u) D N := by
  rw [← Nat.div_div_eq_div_mul]
  exact Nat.le_trans (Nat.div_le_div_right (Nat.le_add_right _ _)) (count_lower g hd N)

end Reach
end IMark.Long.Pulse
