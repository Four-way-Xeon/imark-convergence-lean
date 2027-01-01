import IMark.Research.RayClass23
import IMark.Research.RankRays
import IMark.Research.FiveTest

/-!
# The unmodified game with subtractions 2 and 3

The classification is conditional on the absence of sufficiently late
zero multiples of five. A linear threshold suffices for the six fields
of the earlier ray law. The unmodified game cannot have the empty
catalogue, by the unconditional marks in Later23.
-/

namespace IMark.Long.SparseWaves.RayCode23

open Rank

variable {S : Nat → Prop} {N n : Nat}

theorem actual_tail (N : Nat)
    (p : ∀ x, N ≤ x → 5 ∣ x → value 2 3 x ≠ 0) :
    Tail (fun x => value 2 3 x = 0) (N+200) := by
  refine ⟨by omega,?_,?_⟩
  · intro x hx
    exact updated (by omega) (value_eq 2 3 x)
  · exact fun x hx => p x (by omega)

/-- Direct interface to the earlier ray-counting results. The bound
is on the block index n in the fields of Rays.Law. -/
theorem actual_law (N : Nat)
    (p : ∀ x, N ≤ x → 5 ∣ x → value 2 3 x ≠ 0) :
    IMark.Long.Rays.Law (1700 * (N+200)) := by
  have h := actual_tail N p
  refine ⟨by omega,fun _ _ => p _ (by omega) (by omega),?_,?_,?_,?_,?_⟩
  · intro n hn
    exact h.marked_iff (by omega)
  · intro n hn
    change value 2 3 (10*n+5-1) = 0 ↔
      value 2 3 (10*n-1) = 0 ∧ 8 ∣ n ∧ value 2 3 (10*(n/8)-1) = 0
    rw [show 10*n+5-1=10*n+4 by omega,
      h.odd_law (x := 10*n) (by omega) (by omega)]
    constructor
    · rintro ⟨l,a,d,e⟩
      exact ⟨l,by omega,by rwa [show 10*(n/8)=10*n/8 by omega]⟩
    · rintro ⟨l,d,e⟩
      exact ⟨l,by omega,by omega,by rwa [show 10*n/8=10*(n/8) by omega]⟩
  · intro n hn
    change value 2 3 (5*n+1) = 0 ↔ 2 ∣ n ∧ value 2 3 (5*(n/2)-1) = 0
    rw [h.right_law (x := 5*n) (by omega) (by omega)]
    constructor
    · rintro ⟨d,e⟩
      exact ⟨by omega,by rwa [show 5*(n/2)=5*n/2 by omega]⟩
    · rintro ⟨d,e⟩
      exact ⟨by omega,by rwa [show 5*n/2=5*(n/2) by omega]⟩
  · intro n hn
    change value 2 3 (5*n+2) = 0 ↔ value 2 3 (5*n-1) ≠ 0 ∧
      (2 ∣ n → value 2 3 (5*(n/2)+1) ≠ 0) ∧
      (n%3 = 2 → value 2 3 (5*((n+1)/3)-1) ≠ 0)
    rw [h.rule _ (by omega),Free,show 5*n+2-3=5*n-1 by omega]
    constructor
    · rintro ⟨_,l,a,b⟩
      exact ⟨l,fun d => by rw [show 5*(n/2)+1=(5*n+2)/2 by omega]; exact a (by omega),
        fun d => by rw [show 5*((n+1)/3)-1=(5*n+2)/3 by omega]; exact b (by omega)⟩
    · rintro ⟨l,a,b⟩
      exact ⟨p _ (by omega) (by omega),l,
        fun d => by rw [show (5*n+2)/2=5*(n/2)+1 by omega]; exact a (by omega),
        fun d => by rw [show (5*n+2)/3=5*((n+1)/3)-1 by omega]; exact b (by omega)⟩
  · intro n hn
    change value 2 3 (5*n+3) = 0 ↔ value 2 3 (5*n+1) ≠ 0 ∧
      (¬ 2 ∣ n → value 2 3 (5*((n+1)/2)-1) ≠ 0) ∧
      (3 ∣ n → value 2 3 (5*(n/3)+1) ≠ 0)
    rw [h.rule _ (by omega),Free,show 5*n+3-2=5*n+1 by omega]
    constructor
    · rintro ⟨l,_,a,b⟩
      exact ⟨l,fun d => by rw [show 5*((n+1)/2)-1=(5*n+3)/2 by omega]; exact a (by omega),
        fun d => by rw [show 5*(n/3)+1=(5*n+3)/3 by omega]; exact b (by omega)⟩
    · rintro ⟨l,a,b⟩
      exact ⟨l,p _ (by omega) (by omega),
        fun d => by rw [show (5*n+3)/2=5*((n+1)/2)-1 by omega]; exact a (by omega),
        fun d => by rw [show (5*n+3)/3=5*(n/3)+1 by omega]; exact b (by omega)⟩

theorem actual_nonempty (p : Represents S (value 2 3)) : ∃ r, S r := by
  obtain ⟨b,o⟩ := p.off
  obtain ⟨⟨m,h⟩,a,w⟩ := p
  obtain ⟨x,hx,_,z,d⟩ := Later23.interval (N := a+b+65) (by omega)
  rcases d with d | d
  · exact False.elim (o _ (by omega) d z)
  have e := (four _ (by omega : x%5=4)).mp ((w _ (by omega)).mp z)
  rcases e with ⟨r,u,_⟩ | l
  · exact ⟨r,u⟩
  · have := h.family.shape _ l.1
    omega

/-- Failure of pointwise convergence for the actual game is equivalent
to a unique nonempty catalogue. This does not assert that one exists. -/
theorem actual_iff :
    ¬ Pointwise 2 3 ↔ ∃ S, Represents S (value 2 3) ∧ (∃ r, S r) ∧
      ∀ T, Represents T (value 2 3) → S = T := by
  rw [Stars.pointwise_iff_five (Or.inr ⟨rfl,rfl⟩)]
  constructor
  · intro fail
    have off : Off (value 2 3) := by
      apply Classical.byContradiction
      intro no
      apply fail
      intro b
      apply Classical.byContradiction
      exact fun e => no ⟨b,fun n hn d z => e ⟨n,hn,d,z⟩⟩
    have rule : SelfTail 2 3 0 (value 2 3) := fun n _ => value_eq _ _ n
    obtain ⟨S,p,u⟩ := (classify rule).mp off
    exact ⟨S,p,actual_nonempty p,u⟩
  · rintro ⟨_,p,_⟩ all
    obtain ⟨b,o⟩ := p.off
    obtain ⟨x,hx,d,z⟩ := all b
    exact o _ hx d z

end IMark.Long.SparseWaves.RayCode23
