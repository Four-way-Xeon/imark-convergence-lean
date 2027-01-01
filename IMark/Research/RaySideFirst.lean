import IMark.Research.RayActual14

/-!
# The numerical direction of the first starred tail

In the exceptional regime of the first game, an event resets the value
at offset two to one. Between events this propagates by subtraction.
The only temporary exception to the propagation argument is the block
immediately before an event. A final half-scale comparison settles it.
-/

namespace IMark.Long.Rank.Phase14.Tail

variable {b n m r : Nat}

theorem forced_one (size : 4 ≤ n) (nz : value 1 4 n ≠ 0)
    (one : value 1 4 (n-1) ≠ 1) (four : value 1 4 (n-4) ≠ 1)
    (half : 2 ∣ n → value 1 4 (n/2) ≠ 1)
    (third : 3 ∣ n → value 1 4 (n/3) ≠ 1) : value 1 4 n=1 := by
  apply Nat.le_antisymm _ (by omega)
  apply Nat.le_of_not_gt
  intro large
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega)] at large
  have mem := mem_of_lt_mex large
  simp only [List.mem_cons] at mem
  rcases mem with a|a|a
  · exact four a.symm
  · exact one a.symm
  obtain ⟨x,h,e⟩ := List.mem_map.mp a
  obtain ⟨d,hd,_,_,div,rfl⟩ := mem_divisions.mp h
  simp at hd
  rcases hd with rfl|rfl
  · exact half div e
  exact third div e

theorem avoid_one (size : 4 ≤ n) (child : value 1 4 m=1)
    (play : m=n-1 ∨ m=n-4 ∨ n=2*m) : value 1 4 n ≠ 1 := by
  intro e
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega)] at e
  apply mex_not_mem _
  rw [e.trans child.symm,List.mem_cons,List.mem_cons]
  rcases play with a|a|a
  · exact .inr (.inl (congrArg _ a))
  · exact .inl (congrArg _ a)
  right;right
  apply List.mem_map.mpr
  refine ⟨m,mem_divisions.mpr ⟨2,by simp,by omega,by omega,by omega,by omega⟩,rfl⟩

theorem Law.plain_center (h : Law b) (hn : b+1 ≤ n) (odd : ¬2 ∣ n)
    (unit : ¬3 ∣ n) : value 1 4 (5*n)=1 := by
  have back : left n := (h.left_rule n (by omega)).mpr
    ⟨fun e => unit (((h.triple n (by omega)).mp e).1),
      fun e => h.odd _ (by omega) e (by omega)⟩
  have first : right (n-1) := (h.right_rule (n-1) (by omega)).mpr
    (fun e => by unfold doubled at e;omega)
  unfold left at back
  unfold right at first
  rw [show 5*(n-1)+1=5*n-4 by omega] at first
  exact forced_one (by omega) (h.center _ (by omega)) (by omega) (by omega)
    (by intro;omega) (by intro;omega)

/-- Even when the right flank is exceptional, it cannot carry the value one. -/
theorem Law.right_not_one (h : Law b) (hn : 2*b ≤ n) : value 1 4 (5*n+1) ≠ 1 := by
  have := h.pos
  by_cases hit : doubled n
  · obtain ⟨dv,e⟩ := hit
    have d := ((h.triple _ (by omega)).mp e).1
    exact avoid_one (by omega) (h.plain_center (n := n) (by omega) (by omega) (by omega))
      (.inl (by omega))
  have hz := (h.right_rule _ (by omega)).mpr hit
  unfold right at hz
  omega

theorem Law.left_not_one (h : Law b) (hn : 3*b ≤ n) (no : ¬event n) :
    value 1 4 (5*n-1) ≠ 1 := by
  have := h.pos
  by_cases next : event (n+1)
  · have odd := h.odd _ (by omega) next
    have d := ((h.triple _ (by omega)).mp next).1
    exact avoid_one (by omega) (h.plain_center (n := n-1) (by omega) (by omega) (by omega))
      (.inr (.inl (by omega)))
  have z := (h.left_rule n (by omega)).mpr ⟨no,next⟩
  unfold left at z
  omega

/-- If the previous block was exceptional, its second side is zero.
Otherwise its first side being one excludes one on its second side. -/
private theorem propagate (h : Law b) (size : 9*b ≤ n)
    (prev : ¬event n → value 1 4 (5*(n-1)+2)=1)
    (bound : 3 ∣ 5*n+2 → value 1 4 ((5*n+2)/3) ≠ 1) :
    value 1 4 (5*n+2)=1 := by
  have := h.pos
  apply forced_one (by omega) (h.right_off _ (by omega))
  · rw [show 5*n+2-1=5*n+1 by omega]
    exact h.right_not_one (by omega)
  · rw [show 5*n+2-4=5*n-2 by omega]
    by_cases yes : event n
    · unfold event at yes;omega
    exact avoid_one (by omega) (prev yes) (.inl (by omega))
  · intro d
    rw [show (5*n+2)/2=5*(n/2)+1 by omega]
    exact h.right_not_one (by omega)
  exact bound

theorem Law.usual_two (h : Law b) (size : 27*b ≤ n) (next : ¬event (n+1)) :
    value 1 4 (5*n+2)=1 := by
  obtain ⟨r,lo,hi,mark⟩ := h.nonempty
  have base : event (9*r) := by
    rw [show 9*r=3*(3*r) by omega,h.mult (by omega),h.mult lo]
    exact mark
  suffices all : ∀ m, 9*r ≤ m → ¬ event (m+1) → value 1 4 (5*m+2)=1 from
    all n (by omega) next
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm clean
    have := h.pos
    apply propagate h (by omega)
    · intro no
      have strict : 9*r < m := by
        by_cases eq : 9*r=m
        · rw [eq] at base;contradiction
        omega
      exact ih (m-1) (by omega) (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
    intro dv
    have chain : 3 ∣ m+1 := by omega
    have no : ¬event ((m+1)/3) :=
      fun e => clean ((h.triple _ (by omega)).mpr ⟨chain,e⟩)
    rw [show (5*m+2)/3=5*((m+1)/3)-1 by omega]
    exact h.left_not_one (by omega) no

/-- Even immediately before an event, the first noncentral winning
residue eventually has value exactly one. -/
theorem Law.two (h : Law b) (size : 180*b ≤ n) : value 1 4 (5*n+2)=1 := by
  have := h.pos
  apply propagate h (by omega)
  · intro no
    exact h.usual_two (by omega) (by rwa [Nat.sub_add_cancel (by omega)])
  intro d
  let r := (n+1)/3
  have size' : 60*b ≤ r := by unfold r;omega
  rw [show (5*n+2)/3=5*r-1 by unfold r;omega]
  by_cases hit : event r
  · have odd := h.odd _ (by omega) hit
    have dv := ((h.triple _ (by omega)).mp hit).1
    let j := (r-1)/2
    have enough : 27*b ≤ j := by unfold j;omega
    have clean : ¬event (j+1) := by
      intro yes
      have := ((h.triple _ (by omega)).mp yes).1
      unfold j at *
      omega
    exact avoid_one (by omega) (h.usual_two enough clean) (.inr (.inr (by unfold j;omega)))
  exact h.left_not_one (by omega) hit

theorem eventual_one (fail : ¬ Pointwise 1 4) :
    ∃ B, ∀ n, B ≤ n → value 1 4 (5*n+2)=1 := by
  obtain ⟨b,h⟩ := failure_iff.mp fail
  exact ⟨180*b,fun _ size => h.two size⟩

theorem explicit_one (N : Nat) (off : ∀ x, N ≤ x → 5 ∣ x → value 1 4 x ≠ 0)
    (late : 1404000*(N+200) ≤ n) : value 1 4 (5*n+2)=1 :=
  (SparseWaves.RayCode14.actual_law N off).two (by rw [← Nat.mul_assoc];exact late)

end IMark.Long.Rank.Phase14.Tail
