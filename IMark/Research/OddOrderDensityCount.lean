import IMark.Research.OddOrderDensity

/-!
# From disjoint witnesses to exact counts

The parameter triangle includes each pair exactly once. Filtering
it gives the ordinary counting function, even when the property
under study has no known decision procedure.
-/

namespace IMark.Long.OddOrder.Density
open ParameterTiles

private def triangle : Nat → Pairs
  | 0 => []
  | j+1 => triangle j ++ (List.range j).map fun i => (i+1,j+1)

private theorem triangle_mem (p : Nat × Nat) (j : Nat) :
    p ∈ triangle j ↔ 0<p.1 ∧ p.1<p.2 ∧ p.2≤j := by
  obtain ⟨x,y⟩ := p
  induction j with
  | zero => simp [triangle];omega
  | succ j ih =>
    rw [triangle,List.mem_append,ih,List.mem_map]
    simp only [Prod.mk.injEq,List.mem_range]
    constructor
    · rintro (a|⟨i,hi,rfl,rfl⟩) <;> omega
    rintro ⟨a,b,c⟩
    by_cases d : y≤j
    · exact Or.inl ⟨a,b,d⟩
    exact Or.inr ⟨x-1,by omega,by omega,by omega⟩

private theorem triangle_distinct (j : Nat) : (triangle j).Nodup := by
  induction j with
  | zero => simp [triangle]
  | succ j ih =>
    rw [triangle,List.nodup_append]
    refine ⟨ih,?_,?_⟩
    · apply List.pairwise_map.mpr
      apply List.Pairwise.imp _ List.nodup_range
      intro a b ne eq
      exact ne (Nat.succ.inj (congrArg Prod.fst eq))
    intro p hp q hq eq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    subst p
    have h := (triangle_mem _ _).mp hp
    simp at h
    omega

private theorem triangle_length (j : Nat) : 2*(triangle j).length = j*(j-1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [triangle,List.length_append,List.length_map,List.length_range,
      Nat.add_sub_cancel,Nat.succ_mul j,Nat.mul_add,ih]
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.add_sub_cancel,Nat.mul_succ (j+1) j]
      omega

open Classical in
private noncomputable def keep (P : Nat → Nat → Prop) (p : Nat × Nat) : Bool :=
  decide (P p.1 p.2)

/-- Number of pairs satisfying P in the triangle 0 < u < v < N. -/
noncomputable def count (P : Nat → Nat → Prop) (N : Nat) :=
  ((triangle (N-1)).filter (keep P)).length

variable {P : Nat → Nat → Prop} {a d r s : Nat}

theorem split (P : Nat → Nat → Prop) (N : Nat) :
    2*count P N + 2*count (fun u v => ¬P u v) N = (N-1)*(N-2) := by
  have sum (ps : Pairs) : (ps.filter (keep P)).length +
      (ps.filter (keep (fun u v => ¬P u v))).length = ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      by_cases h : P p.1 p.2 <;>
        simp only [List.filter_cons,keep,h,decide_true,decide_false,not_true_eq_false,
          not_false_eq_true,Bool.false_eq_true,ite_false,ite_true,List.length_cons] at * <;> omega
  unfold count
  rw [← Nat.mul_add,sum,triangle_length,Nat.sub_sub]

theorem count_lower_iff : Lower P a d ↔ ∀ r s, r*d<s*a →
    ∃ M, ∀ N, M≤N → r*((N-1)*(N-2)) < s*(2*count P N) := by
  constructor
  · intro h r s lt
    obtain ⟨M,f⟩ := h r s lt
    refine ⟨M,?_⟩
    intro N hn
    obtain ⟨ps,nd,sz,valid⟩ := f N hn
    apply Nat.lt_of_lt_of_le sz
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply nd.length_le_of_subset
    intro p hp
    obtain ⟨a,b,c,e⟩ := valid _ hp
    exact List.mem_filter.mpr ⟨(triangle_mem _ _).mpr ⟨a,b,by omega⟩,by simp [keep,e]⟩
  intro h r s lt
  obtain ⟨M,f⟩ := h r s lt
  refine ⟨M,?_⟩
  intro N hn
  refine ⟨_,(triangle_distinct (N-1)).filter (keep P),f _ hn,?_⟩
  intro p hp
  obtain ⟨h,e⟩ := List.mem_filter.mp hp
  obtain ⟨a,b,c⟩ := (triangle_mem _ _).mp h
  exact ⟨a,b,by omega,by simpa [keep] using e⟩

theorem count_upper (p : Proportion P a d) (h : a<d) (lt : s*a<r*d) :
    ∃ M, ∀ N, M≤N → s*(2*count P N) < r*((N-1)*(N-2)) := by
  by_cases z : s=0
  · subst s
    have hr : 0<r := by
      by_cases zr : r=0
      · simp [zr] at lt
      omega
    refine ⟨3,?_⟩
    intro N hn
    rw [Nat.zero_mul]
    exact Nat.mul_pos hr (Nat.mul_pos (by omega) (by omega))
  have t : (s-r)*d<s*(d-a) := by
    by_cases sr : s≤r
    · rw [Nat.sub_eq_zero_of_le sr,Nat.zero_mul]
      exact Nat.mul_pos (by omega) (by omega)
    rw [Nat.sub_mul,Nat.mul_sub]
    have lhs := Nat.mul_le_mul_right d (show r≤s by omega)
    omega
  obtain ⟨M,f⟩ := count_lower_iff.mp p.2 _ _ t
  refine ⟨M,?_⟩
  intro N hn
  have g := f N hn
  have eq := congrArg (s * ·) (split P N)
  rw [Nat.mul_add] at eq
  rw [Nat.sub_mul] at g
  omega

end IMark.Long.OddOrder.Density
