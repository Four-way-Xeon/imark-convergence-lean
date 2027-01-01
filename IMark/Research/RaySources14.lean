import IMark.Research.RayLocal14

/-!
# Event propagation for the first game

Direct threshold estimates in heap coordinates replace the weight
assumption in Transfer14Tail. The local source theorem applies to any
sufficiently late outcome recurrence. The final statements use block
indices n with centre 5*n.
-/

namespace IMark.Long.SparseWaves.RayCode14

variable {Z : Nat → Prop} {B n x y : Nat}

def event (Z : Nat → Prop) (n : Nat) := Z (5*n-2)

def mirror (Z : Nat → Prop) (n : Nat) := Z (5*n+2)

namespace Tail

private theorem half (h : Tail Z B) (hx : B ≤ x) (z : Z x)
    (e : 2*y=x) : ¬ Z y := by
  have q := (h.rule _ hx).mp z
  rw [show y=x/2 by omega]
  exact q.2.2.1 (by omega)

private theorem third (h : Tail Z B) (hx : B ≤ x) (z : Z x)
    (e : 3*y=x) : ¬ Z y := by
  have q := (h.rule _ hx).mp z
  rw [show y=x/3 by omega]
  exact q.2.2.2 (by omega)

private theorem left_source (h : Tail Z B) (hn : 50*B ≤ n) (p : event Z n) :
    n%9=0 ∧ event Z (n/3) := by
  have := h.large
  obtain ⟨d,e⟩ := (Certificate.at_center h (x := 5*n) (by omega) (by omega)).1 p
  have q : event Z (n/3) := by
    unfold event
    rwa [show 5*(n/3)=5*n/3 by omega]
  have := ((Certificate.at_center h (x := 5*(n/3)) (by omega) (by omega)).1 q).1
  exact ⟨by omega,q⟩

private theorem right_source (h : Tail Z B) (hn : 50*B ≤ n) (p : mirror Z n) :
    n%9=4 ∧ mirror Z ((n-1)/3) := by
  have := h.large
  obtain ⟨d,e⟩ := (Certificate.at_center h (x := 5*n) (by omega) (by omega)).2 p
  have q : mirror Z ((n-1)/3) := by
    unfold mirror
    rwa [show 5*((n-1)/3)=(5*n-5)/3 by omega]
  have := ((Certificate.at_center h (x := 5*((n-1)/3)) (by omega) (by omega)).2 q).1
  exact ⟨by omega,q⟩

private theorem even_mirror (h : Tail Z B) (hn : 210*B ≤ n) (d : 2 ∣ n) :
    ¬ mirror Z n := by
  have := h.large
  intro r
  have a := (h.right_source (by omega) r).1
  unfold mirror at r
  apply h.half (y := 5*(n/2)+1) (by omega) r (by omega)
  apply (h.rule _ (by omega)).mpr
  refine ⟨h.off _ (by omega) (by omega),?_,?_,fun t => by omega⟩
  · intro z
    have q : mirror Z (n/2-1) := by
      unfold mirror
      rwa [show 5*(n/2-1)+2=5*(n/2)+1-4 by omega]
    have := (h.right_source (by omega) q).1
    omega
  · intro t z
    have q : event Z ((n/2+1)/2) := by
      unfold event
      rwa [show 5*((n/2+1)/2)-2=(5*(n/2)+1)/2 by omega]
    have := (h.left_source (by omega) q).1
    omega

theorem no_mirror (h : Tail Z B) (hn : 640*B ≤ n) : ¬ mirror Z n := by
  have := h.large
  intro r
  by_cases d : 2 ∣ n
  · exact h.even_mirror (by omega) d r
  obtain ⟨a,p⟩ := h.right_source (by omega) r
  exact h.even_mirror (by omega) (by omega) p

theorem odd (h : Tail Z B) (hn : 2600*B ≤ n) (l : event Z n) : ¬ 2 ∣ n := by
  have := h.large
  intro d
  obtain ⟨a,q⟩ := h.left_source (by omega) l
  unfold event at l q
  have m : Z (5*(n/2)-2) := by
    apply Classical.byContradiction
    intro no
    apply h.half (y := 5*(n/2)-1) (by omega) l (by omega)
    apply (h.rule _ (by omega)).mpr
    refine ⟨by rwa [show 5*(n/2)-1-1=5*(n/2)-2 by omega],
      h.off _ (by omega) (by omega),?_,fun t => by omega⟩
    intro t z
    apply h.no_mirror (n := (n/2-1)/2) (by omega)
    unfold mirror
    rwa [show 5*((n/2-1)/2)+2=(5*(n/2)-1)/2 by omega]
  apply h.no_mirror (n := n-1) (by omega)
  unfold mirror
  apply (h.rule _ (by omega)).mpr
  refine ⟨fun z => h.half (by omega) z (by omega) m,?_,fun t => by omega,?_⟩
  · intro z
    have u : event Z (n-1) := by
      unfold event
      rwa [show 5*(n-1)-2=5*(n-1)+2-4 by omega]
    have := (h.left_source (by omega) u).1
    omega
  · intro t z
    apply ((h.rule _ (by omega)).mp z).1
    rwa [show (5*(n-1)+2)/3-1=5*(n/3)-2 by omega]

theorem propagate (h : Tail Z B) (hn : 2600*B ≤ n) (l : event Z n) :
    event Z (3*n) := by
  have := h.large
  have d := h.odd hn l
  unfold event at l ⊢
  apply (h.rule _ (by omega)).mpr
  refine ⟨?_,fun z => h.third (by omega) z (by omega) l,fun t => by omega,fun t => by omega⟩
  rw [show 5*(3*n)-2-1=5*(3*n-1)+2 by omega]
  exact h.no_mirror (by omega)

theorem triple (h : Tail Z B) (hn : 7800*B ≤ n) :
    event Z n ↔ 3 ∣ n ∧ event Z (n/3) := by
  constructor
  · intro l
    obtain ⟨e,p⟩ := h.left_source (by omega) l
    exact ⟨by omega,p⟩
  · rintro ⟨d,p⟩
    have z := h.propagate (by omega) p
    rwa [Nat.mul_div_cancel' d] at z

theorem left (h : Tail Z B) (hn : 7800*B ≤ n) :
    Z (5*n-1) ↔ ¬ event Z n ∧ ¬ event Z (n+1) := by
  have := h.large
  constructor
  · intro z
    unfold event
    refine ⟨?_,?_⟩
    · have a := ((h.rule _ (by omega)).mp z).1
      rwa [show 5*n-1-1=5*n-2 by omega] at a
    · intro p
      apply ((h.rule _ (by omega)).mp p).2.1
      rwa [show 5*(n+1)-2-4=5*n-1 by omega]
  · rintro ⟨a,b⟩
    apply (h.rule _ (by omega)).mpr
    refine ⟨by rw [show 5*n-1-1=5*n-2 by omega]; exact a,
      h.off _ (by omega) (by omega),?_,?_⟩
    · intro d z
      apply h.no_mirror (n := (n-1)/2) (by omega)
      unfold mirror
      rwa [show 5*((n-1)/2)+2=(5*n-1)/2 by omega]
    · intro d z
      apply b
      apply (h.triple (by omega)).mpr
      exact ⟨by omega,by unfold event; rwa [show 5*((n+1)/3)-2=(5*n-1)/3 by omega]⟩

theorem right (h : Tail Z B) (hn : 2000*B ≤ n) :
    Z (5*n+1) ↔ ¬ (2 ∣ n+1 ∧ event Z ((n+1)/2)) := by
  have := h.large
  constructor
  · rintro z ⟨d,p⟩
    unfold event at p
    exact h.half (by omega) z (by omega) p
  · intro a
    apply (h.rule _ (by omega)).mpr
    refine ⟨h.off _ (by omega) (by omega),?_,?_,?_⟩
    · rw [show 5*n+1-4=5*(n-1)+2 by omega]
      exact h.no_mirror (by omega)
    · intro d z
      apply a
      exact ⟨by omega,by unfold event; rwa [show 5*((n+1)/2)-2=(5*n+1)/2 by omega]⟩
    · intro d z
      apply h.no_mirror (n := (n-1)/3) (by omega)
      unfold mirror
      rwa [show 5*((n-1)/3)+2=(5*n+1)/3 by omega]

end Tail

end IMark.Long.SparseWaves.RayCode14
