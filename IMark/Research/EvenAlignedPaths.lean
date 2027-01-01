import Std

/-!
# Filling a common level of the ternary branches

From zero, take exactly h steps of the form `i ↦ 3*i` or
`i ↦ 3*(i+d)` modulo h. If both multipliers 3 and d are units,
all residues are present at that level. The first branch preserves
the number of residues. Unless the level is already full, the other
branch contributes at least one more.
-/

namespace IMark.Long.EvenAligned

variable {h d i j n : Nat}

theorem cancel_mul (cop : Nat.Coprime h d) (same : (d*i)%h = (d*j)%h) :
    i%h = j%h := by
  have diff {a b : Nat} (e : (d*a)%h = (d*b)%h) : h ∣ a-b := by
    have dv := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq e)
    rw [← Nat.mul_sub] at dv
    exact cop.dvd_of_dvd_mul_left dv
  obtain ⟨s,hs⟩ := diff same
  obtain ⟨t,ht⟩ := diff same.symm
  refine Nat.mod_eq_mod_iff.mpr ⟨t,s,?_⟩
  rw [Nat.mul_comm t h, Nat.mul_comm s h]
  omega

private theorem distinct {S : List Nat} (cop : Nat.Coprime h d)
    (nd : S.Nodup) (small : ∀ i ∈ S, i < h) :
    (S.map (fun i => (d*i)%h)).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ nd
  intro i j hi hj ne eq
  have same := cancel_mul cop eq
  rw [Nat.mod_eq_of_lt (small i hi),Nat.mod_eq_of_lt (small j hj)] at same
  exact ne same

private theorem covers {S : List Nat} (nd : S.Nodup) (small : ∀ i ∈ S, i < h)
    (size : h ≤ S.length) (hi : i < h) : i ∈ S := by
  by_cases hit : i ∈ S
  · exact hit
  have sub : i :: S ⊆ List.range h := by
    intro j hj
    apply List.mem_range.mpr
    rcases List.mem_cons.mp hj with rfl | mem
    · exact hi
    exact small _ mem
  have bound := (List.nodup_cons.mpr ⟨hit,nd⟩).length_le_of_subset sub
  simp only [List.length_cons,List.length_range] at bound
  omega

theorem preimage (cop : Nat.Coprime h d) (hi : i < h) :
    ∃ j, j < h ∧ (d*j)%h = i := by
  have nd := distinct cop (List.nodup_range (n := h)) (fun _ e => List.mem_range.mp e)
  have small : ∀ r ∈ (List.range h).map (fun s => (d*s)%h), r < h := by
    intro r hr
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact Nat.mod_lt _ (by omega)
  obtain ⟨j,hj,e⟩ := List.mem_map.mp (covers nd small (by simp) hi)
  exact ⟨j,List.mem_range.mp hj,e⟩

def Path (h d : Nat) : Nat → Nat → Prop
  | 0, i => i = 0
  | n+1, i => ∃ j, j < h ∧ Path h d n j ∧
      (i = (3*j)%h ∨ i = (3*(j+d))%h)

private theorem many_paths (pos : 0 < h) (three : Nat.Coprime h 3)
    (unit : Nat.Coprime h d) (hn : n ≤ h) :
    ∃ S : List Nat, S.Nodup ∧ 0 ∈ S ∧ n ≤ S.length ∧
      ∀ i ∈ S, i < h ∧ Path h d n i := by
  induction n with
  | zero => exact ⟨[0],by simp,by simp,by simp,by simp [Path,pos]⟩
  | succ n ih =>
    obtain ⟨S,nd,zero,size,atS⟩ := ih (by omega)
    let T := S.map (fun i => (3*i)%h)
    have good : T.Nodup := distinct three nd (fun i hi => (atS i hi).1)
    have start : 0 ∈ T := List.mem_map.mpr ⟨0,zero,by simp⟩
    have atT (i : Nat) (hi : i ∈ T) : i < h ∧ Path h d (n+1) i := by
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact ⟨Nat.mod_lt _ pos,j,(atS j hj).1,(atS j hj).2,.inl rfl⟩
    by_cases fresh : ∃ i ∈ S, (3*(i+d))%h ∉ T
    · obtain ⟨i,hi,new⟩ := fresh
      refine ⟨_ :: T,List.nodup_cons.mpr ⟨new,good⟩,List.mem_cons_of_mem _ start,
        by simp [T,size],?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | old
      · exact ⟨Nat.mod_lt _ pos,i,(atS i hi).1,(atS i hi).2,.inr rfl⟩
      exact atT j old
    have closed (i : Nat) (hi : i ∈ S) : (i+d)%h ∈ S := by
      have hit : (3*(i+d))%h ∈ T := Classical.byContradiction fun a => fresh ⟨i,hi,a⟩
      obtain ⟨j,hj,e⟩ := List.mem_map.mp hit
      have eq := cancel_mul three e
      rw [Nat.mod_eq_of_lt (atS j hj).1] at eq
      exact eq ▸ hj
    have multiples (i : Nat) : (d*i)%h ∈ S := by
      induction i with
      | zero => simpa using zero
      | succ i prev =>
        rw [Nat.mul_succ,← Nat.mod_add_mod]
        exact closed _ prev
    have full : List.range h ⊆ S := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := preimage unit (List.mem_range.mp hi)
      exact multiples j
    have count := List.nodup_range.length_le_of_subset full
    simp only [List.length_range] at count
    exact ⟨T,good,start,by simpa [T] using Nat.le_trans hn count,atT⟩

theorem all_paths (pos : 0 < h) (three : Nat.Coprime h 3)
    (unit : Nat.Coprime h d) (hi : i < h) : Path h d h i := by
  obtain ⟨_,nd,_,size,paths⟩ := many_paths pos three unit (Nat.le_refl h)
  exact (paths i (covers nd (fun j hj => (paths j hj).1) size hi)).2

end IMark.Long.EvenAligned
