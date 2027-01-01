import IMark.Research.RaySideCentre

/-!
# Exact numerical letters on either flank of a late event

When a ray hits index n, the values at heaps 5n-7 and 5n-6
are two and three. The doubled signal at 10n-4 has value two.
The left neighbour of the event itself can read a single bit from
the preceding centre.
-/

namespace IMark.Long.Rank.Phase14.Tail

variable {b n : Nat}

theorem Law.doubled_two (h : Law b) (size : 200*b ≤ n) (hit : doubled n) :
    value 1 4 (5*n+1)=2 := by
  have := h.pos
  obtain ⟨dv,e⟩ := hit
  have d := ((h.triple _ (by omega)).mp e).1
  have center := h.plain_center (n := n) (by omega) (by omega) (by omega)
  have side := h.two (n := n-1) (by omega)
  unfold event at e
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega),
    show 5*n+1-4=5*(n-1)+2 by omega,Nat.add_sub_cancel,side,center]
  simp [divValues,divisions,show 0 < 5*n+1 by omega,show 2 ∣ 5*n+1 by omega,
    show ¬3 ∣ 5*n+1 by omega,show (5*n+1)/2=5*((n+1)/2)-2 by omega,e]
  decide

theorem Law.right_exact (h : Law b) (size : 200*b ≤ n) :
    value 1 4 (5*n+1)=2 ↔ doubled n := by
  have := h.pos
  refine ⟨?_,h.doubled_two size⟩
  intro two
  apply Classical.byContradiction
  intro no
  have z := (h.right_rule n (by omega)).mpr no
  unfold right at z
  omega

theorem Law.before_two (h : Law b) (size : 600*b ≤ n) (hit : event n) :
    value 1 4 (5*n-7)=2 := by
  have := h.pos
  have odd := h.odd _ (by omega) hit
  have dv := ((h.triple _ (by omega)).mp hit).1
  have a : left (n-2) := (h.left_rule _ (by omega)).mpr
    ⟨fun e => by have := ((h.triple _ (by omega)).mp e).1;omega,
      fun e => by have := ((h.triple _ (by omega)).mp e).1;omega⟩
  have q : left ((n-1)/2) := (h.left_rule _ (by omega)).mpr
    ⟨fun e => by have := ((h.triple _ (by omega)).mp e).1;omega,
      fun e => by have := ((h.triple _ (by omega)).mp e).1;omega⟩
  unfold left at a q
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega),
    show 5*n-7-4=5*(n-2)-1 by omega,show 5*n-7-1=5*(n-2)+2 by omega,a,h.two (by omega)]
  simp [divValues,divisions,show 0 < 5*n-7 by omega,show 2 ∣ 5*n-7 by omega,
    show ¬3 ∣ 5*n-7 by omega,show (5*n-7)/2=5*((n-1)/2)-1 by omega,q]
  decide

theorem Law.before_three (h : Law b) (size : 600*b ≤ n) (hit : event n) :
    value 1 4 (5*n-6)=3 := by
  have := h.pos
  have odd := h.odd _ (by omega) hit
  obtain ⟨dv,e⟩ := (h.triple _ (by omega)).mp hit
  have a := h.plain_center (n := n-2) (by omega) (by omega) (by omega)
  unfold event at e
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega),
    show 5*n-6-4=5*(n-2) by omega,show 5*n-6-1=5*n-7 by omega,a,h.before_two size hit]
  simp [divValues,divisions,show 0 < 5*n-6 by omega,show ¬2 ∣ 5*n-6 by omega,
    show 3 ∣ 5*n-6 by omega,show (5*n-6)/3=5*(n/3)-2 by omega,e]
  decide

private theorem mex01 (a : Nat) : mex [a,0,1]=(if a=2 then 3 else 2) := by
  split
  · next eq => subst a;decide
  next no =>
    have low := mex_not_mem [a,0,1]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at low
    have le : mex [a,0,1] ≤ 2 := by
      apply Nat.le_of_not_gt
      intro gt
      have mem := mem_of_lt_mex gt
      simp [Ne.symm no] at mem
    omega

theorem Law.event_left (h : Law b) (size : 600*b ≤ n) (hit : event n) :
    value 1 4 (5*n-1)=(if value 1 4 (5*(n-1))=2 then 3 else 2) := by
  have := h.pos
  have odd := h.odd _ (by omega) hit
  have dv := ((h.triple _ (by omega)).mp hit).1
  have one := h.two (n := (n-1)/2) (by omega)
  unfold event at hit
  rw [real_follows (by decide : 0 < 1) (by decide : 1 < 4) 0 _ (by omega),
    show 5*n-1-4=5*(n-1) by omega,show 5*n-1-1=5*n-2 by omega,hit]
  simp [divValues,divisions,show 0 < 5*n-1 by omega,show 2 ∣ 5*n-1 by omega,
    show ¬3 ∣ 5*n-1 by omega,show (5*n-1)/2=5*((n-1)/2)+2 by omega,one,mex01]

end IMark.Long.Rank.Phase14.Tail
