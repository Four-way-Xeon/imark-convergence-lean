import IMark.Research.PlusSeven14
import IMark.Research.RayActual14
import IMark.Research.Thirty
import IMark.Research.PredecessorBounds

/-!
# Detecting pointwise convergence in the first game at 30m+7

The four alternatives transfer a count with a loss of at most two.
This count inequality and the pointwise criterion are unconditional.
A uniform convergence bound would give a positive lower density.
-/

namespace IMark.Long.PlusSeven14

open IMark.Ternary Tracks

def Hit (k : Nat) := Z (30*k+7)
def Centre (m : Nat) := Z (30*m)

instance : DecidablePred Hit := fun _ => by unfold Hit Z; infer_instance
instance : DecidablePred Centre := fun _ => by unfold Centre Z; infer_instance

variable {m k c : Nat}

theorem alternatives_at (h : Centre m) :
    Hit m ∨ Hit (2*m) ∨ Hit (3*m) ∨ Centre (6*m+1) ∧ Hit (6*m+1) := by
  by_cases e : m=0
  · subst m
    exact .inl (by decide +kernel)
  have a := cover (x := 30*m) (by omega) (by omega) h
  rw [show 2*(30*m)+7=30*(2*m)+7 by omega,show 3*(30*m)+7=30*(3*m)+7 by omega,
    show 6*(30*m)+30=30*(6*m+1) by omega,show 6*(30*m)+37=30*(6*m+1)+7 by omega] at a
  exact a

theorem pointwise_iff :
    Rank.Pointwise 1 4 ↔ ∀ N, ∃ k, N ≤ k ∧ Hit k := by
  constructor
  · intro h N
    obtain ⟨m,l,z⟩ := (Train.pointwise_iff_thirty (Or.inl ⟨rfl,rfl⟩)).mp h N
    rcases alternatives_at (m := m) z with q|q|q|⟨_,q⟩ <;> exact ⟨_,by omega,q⟩
  · intro p
    apply (Stars.pointwise_iff_five (Or.inl ⟨rfl,rfl⟩)).mpr
    intro N
    apply Classical.byContradiction
    intro no
    have tail := SparseWaves.RayCode14.actual_tail N
      (fun _ lo d h => no ⟨_,lo,d,h⟩)
    obtain ⟨k,l,z⟩ := p (640*(N+200))
    apply tail.no_mirror (n := 6*k+1) (by omega)
    unfold SparseWaves.RayCode14.mirror
    rw [show 5*(6*k+1)+2=30*k+7 by omega]
    exact z

def last (N : Nat) := 108*max 15552 (432*(6*N+9))+93

/-- A gap through this explicit endpoint suffices to refute pointwise
convergence. The converse requires a hit for every starting index. -/
theorem bounded_iff :
    Rank.Pointwise 1 4 ↔ ∀ N, ∃ k, N ≤ k ∧ k ≤ last N ∧ Hit k := by
  constructor
  · intro h N
    let A := max 15552 (432*(6*N+9))
    have hits := (Stars.pointwise_iff_five (Or.inl ⟨rfl,rfl⟩)).mp h
    obtain ⟨x,lo,hi,⟨r,rfl⟩,z⟩ := (Predecessor.window14 (5*A)).mp (hits _)
    have start : 15552 ≤ A := by unfold A; omega
    have wide : 432*(6*N+9) ≤ A := by unfold A; omega
    obtain ⟨j,_,_,small,l,u,⟨m,rfl⟩,p⟩ := Train.six_short14 (by omega) z
    have pos : 0 < Train.scale j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have a := Nat.div_le_div_left (a := r) small pos
    have b := Nat.div_le_self r (Train.scale j)
    have c : Centre m := by
      unfold Centre Z
      rwa [show 30*m=5*(6*m) by omega]
    change _ ≤ max 669 (108*(5*A-1)+525) at hi
    have E : last N=108*A+93 := rfl
    rcases alternatives_at c with q|q|q|⟨_,q⟩ <;> exact ⟨_,by omega,by omega,q⟩
  · intro h
    apply pointwise_iff.mpr
    intro N
    obtain ⟨k,l,_,z⟩ := h N
    exact ⟨k,l,z⟩

private def first (k : Nat) := if Centre k then k else k/2
private def second (k : Nat) := if Centre k then (k-1)/6 else k/3

private theorem covers (h : Centre m) :
    ∃ k, k ≤ 6*m+1 ∧ Hit k ∧ (first k=m ∨ second k=m) := by
  by_cases p : m=0
  · subst m
    exact ⟨0,by decide,by decide +kernel,.inl (by unfold first; split <;> omega)⟩
  rcases alternatives_at h with a|a|a|⟨b,a⟩
  · exact ⟨m,by omega,a,.inl (by rw [first,ite_eq_left h])⟩
  · have e : ¬ Centre (2*m) := by
      intro z
      apply quotient_ne (d := 2) (.inl rfl) (by omega) _ h
      rw [show 2*(30*m)=30*(2*m) by omega]
      exact z
    exact ⟨2*m,by omega,a,.inl (by rw [first,ite_eq_right e]; omega)⟩
  · have e : ¬ Centre (3*m) := by
      intro z
      apply quotient_ne (d := 3) (.inr rfl) (by omega) _ h
      rw [show 3*(30*m)=30*(3*m) by omega]
      exact z
    exact ⟨3*m,by omega,a,.inr (by rw [second,ite_eq_right e]; omega)⟩
  · exact ⟨6*m+1,by omega,a,.inr (by rw [second,ite_eq_left b]; omega)⟩

theorem count (N : Nat) : tally Centre N ≤ 2*tally Hit (6*N) := by
  let src := (List.range N).filter (fun n => decide (Centre n))
  let dst := (List.range (6*N)).filter (fun n => decide (Hit n))
  have nd : src.Nodup := List.nodup_range.filter _
  have sub : src ⊆ dst.map first ++ dst.map second := by
    intro m h
    obtain ⟨l,t⟩ := List.mem_filter.mp h
    have := List.mem_range.mp l
    obtain ⟨k,u,z,e⟩ := covers (of_decide_eq_true t)
    have mem : k ∈ dst :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),decide_eq_true z⟩
    apply List.mem_append.mpr
    rcases e with b|b
    · exact .inl (List.mem_map.mpr ⟨k,mem,b⟩)
    · exact .inr (List.mem_map.mpr ⟨k,mem,b⟩)
  have size := nd.length_le_of_subset sub
  rw [List.length_append,List.length_map,List.length_map,← Nat.two_mul] at size
  exact size

theorem density (h : PaperBound 1 4 c) (N : Nat) :
    6*N/Train.Bands.width 4 c ≤ 2*tally Hit (6*N) :=
  Nat.le_trans (Train.count_thirty (Or.inl ⟨rfl,rfl⟩) h N) (count N)

end IMark.Long.PlusSeven14
