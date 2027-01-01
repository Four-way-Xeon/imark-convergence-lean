import IMark.Research.RayCatalog23

/-!
# Local sources in arbitrary outcome tails

Only the zero recurrence and the absence of late zero centres are used.
This adapts the two stop arguments of Waves23 to an arbitrary sequence
and replaces the weight budget by a linear bound in the starting index.
-/

namespace IMark.Long.SparseWaves.RayCode23

variable {Z : Nat → Prop} {B x y : Nat}

/-- Zero indicators of any tail of the second game in which all
sufficiently large multiples of five are nonzero. -/
structure Tail (Z : Nat → Prop) (B : Nat) : Prop where
  large : 200 ≤ B
  rule : ∀ n, B ≤ n → (Z n ↔ Free 2 3 Z n)
  off : ∀ x, B ≤ x → 5 ∣ x → ¬ Z x

namespace Tail

private theorem clash (h : Tail Z B) (hx : B ≤ x) (p : Z x)
    (move : y+2=x ∨ y+3=x) : ¬ Z y := by
  have f := (h.rule _ hx).mp p
  rcases move with rfl | rfl
  · exact f.1
  · exact f.2.1

private theorem half (h : Tail Z B) (hx : B ≤ x) (p : Z x)
    (move : 2*y=x) : ¬ Z y := by
  have f := (h.rule _ hx).mp p
  rw [show y=x/2 by omega]
  exact f.2.2.1 (by omega)

private theorem third (h : Tail Z B) (hx : B ≤ x) (p : Z x)
    (move : 3*y=x) : ¬ Z y := by
  have f := (h.rule _ hx).mp p
  rw [show y=x/3 by omega]
  exact f.2.2.2 (by omega)

private theorem force (h : Tail Z B) (hx : B ≤ x) (p : ¬ Z x)
    (a : ¬ Z (x-2)) (b : ¬ Z (x-3)) :
    (2 ∣ x ∧ Z (x/2)) ∨ (3 ∣ x ∧ Z (x/3)) := by
  apply Classical.byContradiction
  intro q
  exact p ((h.rule _ hx).mpr ⟨a,b,fun d e => q (.inl ⟨d,e⟩),fun d e => q (.inr ⟨d,e⟩)⟩)

private theorem pair (h : Tail Z B) (hx : 3*B ≤ x) (hd : 5 ∣ x) :
    Z (x+2) ∨ Z (x+3) := by
  by_cases e : Z (x+2)
  · exact Or.inl e
  right
  apply Classical.byContradiction
  intro f
  apply h.off (x := x+5) (by omega) (by omega)
  apply (h.rule _ (by omega)).mpr
  exact ⟨f,e,fun d => h.off _ (by omega) (by omega),fun d => h.off _ (by omega) (by omega)⟩

private theorem before (h : Tail Z B) (hx : 4*B ≤ x) (hd : 5 ∣ x) :
    Z (x-2) ∨ Z (x-3) := by
  have := h.large
  have p := h.pair (x := x-5) (by omega) (by omega)
  rw [show x-5+2=x-3 by omega,show x-5+3=x-2 by omega] at p
  exact p.symm

private theorem after_left (h : Tail Z B) (hx : 4*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x-1)) : Z (x+3) := by
  have := h.large
  exact (h.pair (by omega : 3*B ≤ x) hd).resolve_left
    (fun p => h.clash (by omega) p (by omega) l)

private theorem after_right (h : Tail Z B) (hx : 4*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x+1)) : Z (x+2) :=
  (h.pair (by omega : 3*B ≤ x) hd).resolve_right
    (fun p => h.clash (by omega) p (by omega) l)

theorem separated (h : Tail Z B) (hx : 4*B ≤ x) (hd : 10 ∣ x)
    (l : Z (x-1)) : ¬ Z (x/2-1) := by
  have := h.large
  have p := (h.before hx (by omega)).resolve_right (h.clash (by omega) l (by omega))
  exact h.half (by omega) p (by omega)

private theorem aligned (h : Tail Z B) (hx : 4*B ≤ x) (hd : 30 ∣ x)
    (f : ¬ Z (x-3)) : Z (x-1) := by
  have := h.large
  have e := (h.before hx (by omega)).resolve_right f
  apply (h.rule _ (by omega)).mpr
  rw [Free,show x-1-2=x-3 by omega]
  exact ⟨f,h.clash (by omega) e (by omega),fun d => by omega,fun d => by omega⟩

private theorem break_left (h : Tail Z B) (hx : 20*B ≤ x) (hd : 180 ∣ x)
    (l : Z (x-1)) : ¬ Z (x-6) := by
  have := h.large
  intro p
  apply h.separated (by omega : 4*B ≤ x) (by omega) l
  exact h.aligned (by omega) (by omega) (h.half (by omega) p (by omega))

private theorem break_right (h : Tail Z B) (hx : 20*B ≤ x) (hd : 180 ∣ x) :
    ¬ Z (x-4) := by
  have := h.large
  intro f
  have p : Z (x-3) := (h.before (by omega : 4*B ≤ x) (by omega)).resolve_left
    (fun q => h.clash (by omega) q (by omega) f)
  have q : Z (x-8) := by
    apply Classical.byContradiction
    intro g
    rcases h.force (by omega) (h.off (x := x-5) (by omega) (by omega))
      (h.clash (by omega) f (by omega)) (by rwa [show x-5-3=x-8 by omega]) with
      ⟨d,_⟩ | ⟨d,_⟩ <;> omega
  have r : Z (x-9) := by
    apply Classical.byContradiction
    intro g
    rcases h.force (by omega) (h.clash (y := x-7) (by omega) f (by omega))
      (by rwa [show x-7-2=x-9 by omega]) (h.clash (by omega) q (by omega)) with
      ⟨d,_⟩ | ⟨d,_⟩ <;> omega
  exact h.third (by omega) p (y := x/3-1) (by omega)
    (h.aligned (by omega) (by omega) (h.third (by omega) r (by omega)))

private theorem born_left (h : Tail Z B) (hx : 15*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x-1)) (old : ¬ Z (x-6)) : 3 ∣ x ∧ Z (x/3-1) := by
  have := h.large
  have absent := h.clash (y := x-3) (by omega) l (by omega)
  rcases h.force (by omega) absent (h.off _ (by omega) (by omega))
    (by rwa [show x-3-3=x-6 by omega]) with ⟨d,e⟩ | ⟨d,e⟩
  · have z := h.after_right (x := (x-5)/2) (by omega) (by omega)
      (by rwa [show (x-5)/2+1=(x-3)/2 by omega])
    exact False.elim (h.half (by omega) l (by omega) z)
  · exact ⟨by omega,by rwa [show x/3-1=(x-3)/3 by omega]⟩

private theorem born_right (h : Tail Z B) (hx : 15*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x+1)) (old : ¬ Z (x-4)) : 2 ∣ x ∧ Z (x/2-1) := by
  have := h.large
  have absent := h.clash (y := x-2) (by omega) l (by omega)
  rcases h.force (by omega) absent (by rwa [show x-2-2=x-4 by omega])
    (h.off _ (by omega) (by omega)) with ⟨d,e⟩ | ⟨d,e⟩
  · exact ⟨by omega,by rwa [show x/2-1=(x-2)/2 by omega]⟩
  · have z := h.after_right (x := (x-5)/3) (by omega) (by omega)
      (by rwa [show (x-5)/3+1=(x-2)/3 by omega])
    exact False.elim (h.third (by omega) l (by omega) z)

private theorem source_left (h : Tail Z B) (hx : 50*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x-1)) : (3 ∣ x ∧ Z (x/3-1)) ∨
    (Z (x-6) ∧ 3 ∣ x-5 ∧ Z ((x-5)/3-1)) := by
  have := h.large
  apply Classical.byContradiction
  intro bad
  have run (j : Nat) (hj : j ≤ 36) : Z (x-5*j-1) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero => simpa using l
      | succ j =>
        have p := ih j (by omega) (by omega)
        rw [show x-5*(j+1)-1=x-5*j-6 by omega]
        apply Classical.byContradiction
        intro no
        obtain ⟨d,e⟩ := h.born_left (by omega) (by omega) p no
        by_cases first : j=0
        · subst j
          exact bad (Or.inl (by simpa using And.intro d e))
        by_cases second : j=1
        · subst j
          apply bad
          right
          rw [show x-6=x-5*1-1 by omega]
          exact ⟨p,by simpa using d,by simpa using e⟩
        have z := h.after_left (x := (x-5*j)/3) (by omega) (by omega) e
        exact h.third (by omega) (ih (j-2) (by omega) (by omega)) (by omega) z
  let m := 180*(x/180)
  let i := (x-m)/5
  have k : 180 ∣ m ∧ x-5*i=m ∧ i ≤ 35 ∧ 20*B ≤ m := by unfold i m; omega
  apply h.break_left k.2.2.2 k.1 (by rw [← k.2.1]; exact run i (by omega))
  rw [show m-6=x-5*(i+1)-1 by omega]
  exact run _ (by omega)

private theorem source_right (h : Tail Z B) (hx : 50*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x+1)) : 2 ∣ x ∧ Z (x/2-1) := by
  have := h.large
  apply Classical.byContradiction
  intro bad
  have run (j : Nat) (hj : j ≤ 36) : Z (x-5*j+1) := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero => simpa using l
      | succ j =>
        have p := ih j (by omega) (by omega)
        rw [show x-5*(j+1)+1=x-5*j-4 by omega]
        apply Classical.byContradiction
        intro no
        obtain ⟨d,e⟩ := h.born_right (by omega) (by omega) p no
        by_cases first : j=0
        · subst j
          exact bad (by simpa using And.intro d e)
        have z := h.after_left (x := (x-5*j)/2) (by omega) (by omega) e
        exact h.half (by omega) (ih (j-1) (by omega) (by omega)) (by omega) z
  let m := 180*(x/180)
  let i := (x-m)/5
  have k : 180 ∣ m ∧ x-5*i=m ∧ i ≤ 35 ∧ 20*B ≤ m := by unfold i m; omega
  apply h.break_right k.2.2.2 k.1
  rw [show m-4=x-5*(i+1)+1 by omega]
  exact run _ (by omega)

private theorem allowed (h : Tail Z B) (hx : 50*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x-1)) : x%3 ≠ 1 := by
  rcases h.source_left hx hd l with ⟨d,_⟩ | ⟨_,d,_⟩ <;> omega

private theorem odd_source (h : Tail Z B) (hx : 300*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x-1)) (odd : ¬ 2 ∣ x) (d : 3 ∣ x) :
    8 ∣ x-5 ∧ Z ((x-5)/8-1) := by
  have := h.large
  have a : ¬ Z (x-6) := by
    intro z
    apply h.allowed (x := x-5) (by omega) (by omega) _ (by omega)
    rwa [show x-5-1=x-6 by omega]
  have q : Z (x-7) := by
    apply Classical.byContradiction
    intro no
    rcases h.force (by omega) (h.clash (y := x-4) (by omega) l (by omega))
      (by rwa [show x-4-2=x-6 by omega]) (by rwa [show x-4-3=x-7 by omega]) with
      ⟨t,_⟩ | ⟨t,_⟩ <;> omega
  rcases h.force (by omega) (h.half (y := (x-1)/2) (by omega) l (by omega))
    (h.off _ (by omega) (by omega)) (h.half (by omega) q (by omega)) with ⟨t,e⟩ | ⟨t,_⟩
  · obtain ⟨u,p⟩ := h.source_right (x := (x-5)/4) (by omega) (by omega)
      (by rwa [show (x-5)/4+1=(x-1)/2/2 by omega])
    exact ⟨by omega,by rwa [show (x-5)/8=(x-5)/4/2 by omega]⟩
  · omega

private theorem odd_excluded (h : Tail Z B) (hx : 2000*B ≤ x) (hd : 5 ∣ x)
    (l : Z (x-1)) (odd : ¬ 2 ∣ x) : ¬ 3 ∣ x := by
  have := h.large
  intro d
  obtain ⟨u,p⟩ := h.odd_source (by omega) hd l odd d
  have q : Z (x/3-1) := by
    rcases h.source_left (by omega) hd l with ⟨_,z⟩ | ⟨_,d',_⟩
    · exact z
    · omega
  have a : ¬ 3 ∣ x/3 := by
    intro e
    have := (h.odd_source (by omega) (by omega) q (by omega) e).1
    omega
  have := h.allowed (by omega) (by omega) q
  have res : (x-5)/8 % 9 = 8 := by omega
  rcases h.source_left (by omega) (by omega) p with ⟨t,_⟩ | ⟨_,t,e⟩
  · omega
  · exact h.allowed (by omega) (by omega) e (by omega)

/-- An even left exception propagates in both directions by a factor
of three once all the required followers are inside the tail. -/
theorem even_law (h : Tail Z B) (hx : 2100*B ≤ x) (hd : 10 ∣ x) :
    Z (x-1) ↔ 3 ∣ x ∧ Z (x/3-1) := by
  have := h.large
  constructor
  · intro l
    rcases h.source_left (by omega) (by omega) l with a | ⟨p,d,_⟩
    · exact a
    · exact False.elim (h.odd_excluded (x := x-5) (by omega) (by omega)
        (by rwa [show x-5-1=x-6 by omega]) (by omega) d)
  · rintro ⟨d,p⟩
    apply (h.rule _ (by omega)).mpr
    refine ⟨fun z => h.third (by omega) z (by omega) p,?_,fun t => by omega,
      fun t => by omega⟩
    intro z
    have := (h.source_right (x := x-5) (by omega) (by omega)
      (by rwa [show x-5+1=x-1-3 by omega])).1
    omega

theorem right_law (h : Tail Z B) (hx : 100*B ≤ x) (hd : 5 ∣ x) :
    Z (x+1) ↔ 2 ∣ x ∧ Z (x/2-1) := by
  have := h.large
  refine ⟨h.source_right (by omega) hd,?_⟩
  rintro ⟨d,p⟩
  have := h.allowed (by omega) (by omega) p
  apply (h.rule _ (by omega)).mpr
  refine ⟨?_,fun z => h.half (by omega) z (by omega) p,fun t => by omega,
    fun t => by omega⟩
  intro z
  apply h.separated (by omega : 4*B ≤ x) (by omega) _ p
  rwa [show x-1=x+1-2 by omega]

private theorem eighth_div (d : 10 ∣ x) (p : 3 ∣ x) (e : 8 ∣ x) :
    5 ∣ x/8 ∧ 3 ∣ x/8 := by
  have : 120 ∣ x := by omega
  constructor <;> omega

private theorem odd_return (h : Tail Z B) (hx : 17000*B ≤ x) (hd : 10 ∣ x)
    (l : Z (x-1)) (d : 8 ∣ x) (q : Z (x/8-1)) : Z (x+4) := by
  have := h.large
  have := ((h.even_law (by omega) hd).mp l).1
  have r := (h.right_law (x := x/4) (by omega) (by omega)).mpr
    ⟨by omega,by rwa [show x/4/2=x/8 by omega]⟩
  apply (h.rule _ (by omega)).mpr
  refine ⟨fun z => h.clash (by omega) z (by omega) l,?_,?_,fun t => by omega⟩
  · intro z
    rw [show x+4-3=x+1 by omega] at z
    exact h.separated (by omega) hd l (((h.right_law (by omega) (by omega)).mp z).2)
  · intro _ z
    exact h.half (by omega) z (by omega) r

theorem odd_law (h : Tail Z B) (hx : 17000*B ≤ x) (hd : 10 ∣ x) :
    Z (x+4) ↔ Z (x-1) ∧ 8 ∣ x ∧ 2 ∣ x/8 ∧ Z (x/8-1) := by
  have := h.large
  have cap : 2000*B ≤ x/8 := by omega
  constructor
  · intro p
    have l : Z (x-1) := by
      have a : Z (x+5-1) := by rwa [show x+5-1=x+4 by omega]
      rcases h.source_left (by omega) (by omega) a with ⟨d,_⟩ | ⟨q,_,_⟩
      · exact False.elim (h.odd_excluded (by omega) (by omega) a (by omega) d)
      · rwa [show x-1=x+5-6 by omega]
    have d := ((h.even_law (by omega) hd).mp l).1
    rcases h.force (by omega) (h.half (y := x/2+2) (by omega) p (by omega))
      (h.off _ (by omega) (by omega))
      (by rw [show x/2+2-3=x/2-1 by omega]; exact h.separated (by omega) hd l) with
      ⟨u,z⟩ | ⟨u,_⟩
    · obtain ⟨w,e⟩ := (h.right_law (x := x/4) (by omega) (by omega)).mp
        (by rwa [show x/4+1=(x/2+2)/2 by omega])
      rw [show x/4/2=x/8 by omega] at e
      have h8 : 8 ∣ x := by omega
      obtain ⟨a,g⟩ := eighth_div hd d h8
      refine ⟨l,h8,?_,e⟩
      exact Classical.byContradiction fun o =>
        h.odd_excluded cap a e o g
    · omega
  · rintro ⟨l,d,_,q⟩
    exact h.odd_return hx hd l d q

end Tail
end IMark.Long.SparseWaves.RayCode23
