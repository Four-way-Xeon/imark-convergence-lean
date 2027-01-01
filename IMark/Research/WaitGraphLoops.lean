import IMark.Research.WaitGraphDigits

/-!
# Short loops in a finite simultaneous reader

A path of at least n letters revisits a state within its first n
letters, where n is the length of the supplied state list. The list
may have duplicate entries. Loops can be deleted or inserted while
preserving acceptance. The exact change in either numerical coordinate
is a prefix increment times the scale of the remaining suffix.
-/

namespace IMark.Driven.Joint

variable {b : Nat} {Q : Type}

def copies (v : List (Letter b)) : Nat → List (Letter b)
  | 0 => []
  | n+1 => v ++ copies v n

theorem fst_mono (hb : 0 < b) (u v : List (Letter b)) : fst u ≤ fst (u++v) := by
  rw [fst_append]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)) (Nat.le_add_right _ _)

theorem snd_mono (hb : 0 < b) (u v : List (Letter b)) : snd u ≤ snd (u++v) := by
  rw [snd_append]
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)) (Nat.le_add_right _ _)

theorem fst_increment (hb : 0 < b) (u v t : List (Letter b)) :
    fst ((u++v)++t) = fst (u++t) + b^t.length*(fst (u++v)-fst u) := by
  rw [fst_append (u++v),fst_append u t,Nat.add_right_comm,← Nat.mul_add,
    Nat.add_sub_of_le (fst_mono hb u v)]

theorem snd_increment (hb : 0 < b) (u v t : List (Letter b)) :
    snd ((u++v)++t) = snd (u++t) + b^t.length*(snd (u++v)-snd u) := by
  rw [snd_append (u++v),snd_append u t,Nat.add_right_comm,← Nat.mul_add,
    Nat.add_sub_of_le (snd_mono hb u v)]

namespace Reader

variable (A : Reader b Q)

private theorem repeat_index (f : Nat → Q) :
    ∃ i j, i < j ∧ j ≤ A.states.length ∧ f j = f i := by
  apply Classical.byContradiction
  intro no
  let seen := (List.range (A.states.length+1)).map f
  have nd : seen.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt same
    simp only [seen,List.length_map,List.length_range] at hi hj
    simp only [seen,List.getElem_map,List.getElem_range] at same
    exact no ⟨i,j,lt,by omega,same.symm⟩
  have le := nd.length_le_of_subset (l₂ := A.states) (fun {_} _ => A.complete _)
  simp only [seen,List.length_map,List.length_range] at le
  omega

theorem cut (q : Q) (w : List (Letter b)) (long : A.states.length ≤ w.length) :
    ∃ u v t, w=(u++v)++t ∧ 0<v.length ∧ (u++v).length ≤ A.states.length ∧
      A.run q (u++v)=A.run q u := by
  obtain ⟨i,j,lt,le,eq⟩ := A.repeat_index (fun k => A.run q (w.take k))
  have back : (w.take j).take i = w.take i := by
    rw [List.take_take,Nat.min_eq_left (Nat.le_of_lt lt)]
  refine ⟨(w.take j).take i,(w.take j).drop i,w.drop j,?_,?_,?_,?_⟩
  · rw [List.take_append_drop,List.take_append_drop]
  · rw [List.length_drop,List.length_take]
    omega
  · rw [List.take_append_drop,List.length_take]
    omega
  · rw [List.take_append_drop,back]
    exact eq

theorem skip (q : Q) (u v t : List (Letter b)) (loop : A.run q (u++v)=A.run q u) :
    A.run q ((u++v)++t) = A.run q (u++t) := by
  rw [run_append,loop,A.run_append q u t]

theorem pump (q : Q) (u v t : List (Letter b)) (loop : A.run q (u++v)=A.run q u) (k : Nat) :
    A.run q (u++(copies v k++t)) = A.run q (u++t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [copies,List.append_assoc,← List.append_assoc u,A.skip q u v _ loop]
    exact ih

theorem shorten (q : Q) (w : List (Letter b)) :
    ∃ t, t.length<A.states.length ∧ A.run q t=A.run q w := by
  by_cases short : w.length<A.states.length
  · exact ⟨w,short,rfl⟩
  obtain ⟨u,v,t,e,hv,_,loop⟩ := A.cut q w (by omega)
  obtain ⟨s,hs,eq⟩ := shorten q (u++t)
  rw [e]
  exact ⟨s,hs,eq.trans (A.skip q u v t loop).symm⟩
termination_by w.length
decreasing_by rw [e]; simp only [List.length_append]; omega

end Reader

end IMark.Driven.Joint
