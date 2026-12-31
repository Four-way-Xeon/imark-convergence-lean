import IMark.Research.ComplexityAutomatic

/-!
# Changing an automatic sequence to a power of its base

For the most-significant-digit model on positive integers, automaticity
is invariant under grouping any fixed positive number of digits. In
the reverse direction a state records the old machine's state after
each possible incomplete digit. This is the classical base-power
invariance argument, specialized to the DigitMachine interface.
-/

namespace IMark.Long.Complexity.Automatic

variable {f : Nat → Nat} {b d N : Nat}

/-- A bounded code for an equivalence relation on prefixes. -/
private def Recorded (R : Nat → Nat → Prop) :=
  ∃ K, ∃ tag : Nat → Fin K, ∀ x y, tag x = tag y ↔ R x y

private theorem Recorded.both {R S : Nat → Nat → Prop} (r : Recorded R) (s : Recorded S) :
    Recorded (fun x y => R x y ∧ S x y) := by
  obtain ⟨A,p,hp⟩ := r
  obtain ⟨B,q,hq⟩ := s
  let pair := fun n => (⟨(p n).val + A*(q n).val, pair_lt (p n).isLt (q n).isLt⟩ : Fin (A*B))
  refine ⟨A*B,pair,?_⟩
  intro x y
  change pair x = pair y ↔ R x y ∧ S x y
  rw [← hp,← hq]
  constructor
  · intro e
    obtain ⟨h,k⟩ := pair_unique (p x).isLt (p y).isLt (congrArg Fin.val e)
    exact ⟨Fin.ext h,Fin.ext k⟩
  · rintro ⟨ep,eq⟩
    unfold pair
    simp [ep,eq]

private theorem Recorded.vector {R : Nat → Nat → Nat → Prop} (L : Nat)
    (each : ∀ i, Recorded (R i)) :
    Recorded (fun x y => ∀ i, i < L → R i x y) := by
  induction L with
  | zero => exact ⟨1,fun _ => 0,fun _ _ => by simp⟩
  | succ L ih =>
    have combined := ih.both (each L)
    obtain ⟨K,tag,same⟩ := combined
    refine ⟨K,tag,?_⟩
    intro x y
    rw [same]
    constructor
    · rintro ⟨g,h⟩ i hi
      by_cases e : i = L
      · rwa [e]
      exact g i (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega), h L (by omega)⟩

/-- Choose one positive representative of every occupied state.
Transitions from unoccupied states can be set arbitrarily. -/
private theorem of_recorded {R : Nat → Nat → Prop} (r : Recorded R)
    (reads : ∀ x y, 0 < x → 0 < y → R x y → f x = f y)
    (next : ∀ x y, 0 < x → 0 < y → R x y → ∀ a < b, R (b*x+a) (b*y+a)) :
    Automatic b f := by
  classical
  obtain ⟨K,tag,same⟩ := r
  let occupied := fun s => ∃ x, 0 < x ∧ tag x = s
  let rep := fun s => if h : occupied s then Classical.choose h else 0
  have good (x) (hx : 0 < x) :
      0 < rep (tag x) ∧ R x (rep (tag x)) := by
    have h : occupied (tag x) := ⟨x,hx,rfl⟩
    have e := Classical.choose_spec h
    unfold rep
    rw [dite_eq_left h]
    exact ⟨e.1,(same _ _).mp e.2.symm⟩
  refine ⟨K,⟨tag,fun s a => tag (b*rep s+a.val),fun s => f (rep s),?_,?_⟩⟩
  · intro x hx a
    obtain ⟨hp,e⟩ := good x hx
    exact (same _ _).mpr (next _ _ hx hp e _ a.isLt)
  · intro x hx
    obtain ⟨hp,e⟩ := good x hx
    exact reads _ _ hx hp e

/-- One new digit is a block of d old digits. -/
theorem power (aut : Automatic b f) (hd : 0 < d) : Automatic (b^d) f := by
  by_cases hb : 1 < b
  · obtain ⟨N,⟨M⟩⟩ := aut
    apply of_recorded (R := fun x y => M.state x = M.state y) ⟨N,M.state,fun _ _ => Iff.rfl⟩
    · intro x y hx hy e
      rw [M.correct x hx,M.correct y hy,e]
    · intro x y hx hy e a ha
      exact M.append_digits hb hx hy e ha
  rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
  · rwa [Nat.zero_pow hd]
  · rwa [Nat.one_pow]

/-- It suffices to know how a prefix behaves under every extension
of length strictly less than d. Appending a single digit either keeps
such a suffix incomplete or finishes a whole digit in the old base. -/
theorem of_power (aut : Automatic (b^d) f) (hd : 0 < d) : Automatic b f := by
  obtain ⟨N,⟨M⟩⟩ := aut
  let R := fun x y => ∀ r, r < d → ∀ t, t < b^r →
    M.state (b^r*x+t) = M.state (b^r*y+t)
  have recd : Recorded R := by
    apply Recorded.vector d
    intro r
    apply Recorded.vector (b^r)
    intro t
    exact ⟨N,fun x => M.state (b^r*x+t),fun _ _ => Iff.rfl⟩
  have old {x y} (e : R x y) : M.state x = M.state y := by
    simpa using e 0 hd 0 (by simp)
  apply of_recorded recd
  · intro x y hx hy e
    rw [M.correct x hx,M.correct y hy,old e]
  intro x y hx hy e a ha r hr t ht
  have bound : b^r*a+t < b^(r+1) := by
    have h := Nat.mul_le_mul_left (b^r) ha
    rw [Nat.mul_succ] at h
    rw [Nat.pow_succ]
    omega
  have expand (n : Nat) : b^r*(b*n+a)+t = b^(r+1)*n+(b^r*a+t) := by
    rw [Nat.mul_add,Nat.add_assoc,Nat.pow_succ,Nat.mul_assoc]
  rw [expand,expand]
  by_cases h : r+1 < d
  · exact e _ h _ bound
  rw [show r+1 = d by omega] at bound ⊢
  let digit : Fin (b^d) := ⟨b^r*a+t,bound⟩
  rw [M.update x hx digit,M.update y hy digit,old e]

/-- The two directions use the same convention for the unrestricted
symbol at zero. -/
theorem power_iff (hd : 0 < d) : Automatic (b^d) f ↔ Automatic b f :=
  ⟨fun h => h.of_power hd,fun h => h.power hd⟩

end IMark.Long.Complexity.Automatic
