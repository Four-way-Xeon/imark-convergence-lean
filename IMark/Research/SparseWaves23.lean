import IMark.Research.SparseWaves

/-!
# Independent interventions for subtractions 2 and 3

A centre x creates exceptions near x, 2x and 4x. A centre at 4x
can share one of these exceptions. Centres at ratios 2 and 8 are
excluded in this construction. All divisions use the altered play.
-/

namespace IMark.Long.SparseWaves.Triple

variable {E S : Nat → Prop} {x y : Nat}

structure Family (E : Nat → Prop) : Prop where
  shape : ∀ x, E x → 30 ∣ x ∧ 30 ≤ x
  next : ∀ x, E x → E (3*x)
  noDouble : ∀ x, E x → ¬ E (2*x)
  eight : ∀ x, E x → ¬ E (8*x)

def Quad (E : Nat → Prop) (x : Nat) := 4 ∣ x ∧ E (x/4)

def hit (E : Nat → Prop) (x : Nat) : Prop :=
  (x%5 = 1 ∧ Twice E (x-1)) ∨
  (x%5 = 2 ∧ ¬ E (x-2) ∧ ¬ Quad E (x-2) ∧ ¬ E (x+3)) ∨
  (x%5 = 3 ∧ ¬ Twice E (x-3) ∧ ¬ Twice E (x+2)) ∨
  (x%5 = 4 ∧ E (x+1))

def dropAt (E : Nat → Prop) (x : Nat) := Birth E (x+3)

theorem no_five (E : Nat → Prop) (hx : x%5 = 0) : ¬ hit E x := by
  simp [hit,hx]

private theorem one (E : Nat → Prop) (hx : x%5 = 1) :
    hit E x ↔ Twice E (x-1) := by simp [hit,hx]

private theorem two (E : Nat → Prop) (hx : x%5 = 2) :
    hit E x ↔ ¬ E (x-2) ∧ ¬ Quad E (x-2) ∧ ¬ E (x+3) := by simp [hit,hx]

private theorem three (E : Nat → Prop) (hx : x%5 = 3) :
    hit E x ↔ ¬ Twice E (x-3) ∧ ¬ Twice E (x+2) := by simp [hit,hx]

private theorem four (E : Nat → Prop) (hx : x%5 = 4) :
    hit E x ↔ E (x+1) := by simp [hit,hx]

theorem Family.bshape (h : Family E) (e : Twice E x) : 60 ∣ x ∧ 60 ≤ x := by
  obtain ⟨_,p⟩ := e
  have := h.shape _ p
  omega

theorem Family.cshape (h : Family E) (e : Quad E x) : 120 ∣ x ∧ 120 ≤ x := by
  obtain ⟨_,p⟩ := e
  have := h.shape _ p
  omega

theorem Family.ab (h : Family E) (a : E x) (b : Twice E y) (l : x ≤ y+5) (r : y ≤ x+5) :
    False := by
  have := h.shape _ a
  have := h.bshape b
  apply h.noDouble _ b.2
  rwa [show 2*(y/2) = x by omega]

theorem Family.bc (h : Family E) (a : Twice E x) (b : Quad E y) (l : x ≤ y+5) (r : y ≤ x+5) :
    False := by
  have := h.bshape a
  have := h.cshape b
  apply h.noDouble _ b.2
  rw [show 2*(y/4) = x/2 by omega]
  exact a.2

private theorem Family.zero (h : Family E) (hx : 3 ≤ x) (hr : x%5 = 0) :
    ¬ Free 2 3 (hit E) x := by
  rintro ⟨a,b,_⟩
  rw [three _ (by omega)] at a
  rw [two _ (by omega)] at b
  have aux {t} (ht : t ≤ x) (hl : x ≤ t+5) (f : Twice E t) : False :=
    b ⟨fun e => h.ab e f (by omega) (by omega),fun e => h.bc f e (by omega) (by omega),
      fun e => h.ab e f (by omega) (by omega)⟩
  exact a ⟨aux (by omega) (by omega),aux (by omega) (by omega)⟩

private theorem Family.free_one (h : Family E) (hx : 3 ≤ x) (hr : x%5 = 1) :
    Free 2 3 (hit E) x ↔ Twice E (x-1) := by
  constructor
  · rintro ⟨_,a,b,_⟩
    rw [three _ (by omega),show x-3+2 = x-1 by omega] at a
    apply Classical.byContradiction
    intro miss
    have p : Twice E (x-3-3) := Classical.byContradiction (fun v => a ⟨v,miss⟩)
    have := h.bshape p
    apply b (by omega)
    rw [three _ (by omega)]
    exact ⟨fun e => h.ab p.2 e (by omega) (by omega),fun e => h.ab p.2 e (by omega) (by omega)⟩
  · intro p
    have := h.bshape p
    refine ⟨?_,?_,fun he => by omega,fun ht => by omega⟩
    · rw [four _ (by omega)]
      exact fun a => h.ab a p (by omega) (by omega)
    · rw [three _ (by omega),show x-3+2 = x-1 by omega]
      exact fun a => a.2 p

private theorem free_two (E : Nat → Prop) (hx : 3 ≤ x) (hr : x%5 = 2) :
    Free 2 3 (hit E) x ↔ ¬ E (x-2) ∧ ¬ Quad E (x-2) ∧
      (3 ∣ x → ¬ E ((x+3)/3)) := by
  have e : (2 ∣ x → ¬ hit E (x/2)) ↔ ¬ Quad E (x-2) := by
    constructor
    · rintro h ⟨d,a⟩
      apply h (by omega)
      rw [one _ (by omega)]
      exact ⟨by omega,by rwa [show (x/2-1)/2 = (x-2)/4 by omega]⟩
    · intro h d a
      rw [one _ (by omega)] at a
      apply h
      exact ⟨by have := a.1; omega,by rw [show (x-2)/4 = (x/2-1)/2 by omega]; exact a.2⟩
  have t (ht : 3 ∣ x) : hit E (x/3) ↔ E ((x+3)/3) := by
    rw [four _ (by omega),show x/3+1 = (x+3)/3 by omega]
  unfold Free
  rw [four (x := x-3) _ (by omega),show x-3+1 = x-2 by omega,e]
  exact ⟨fun h => ⟨h.2.1,h.2.2.1,fun d p => h.2.2.2 d ((t d).mpr p)⟩,
    fun h => ⟨no_five _ (by omega),h.1,h.2.1,fun d p => h.2.2 d ((t d).mp p)⟩⟩

private theorem Family.free_three (h : Family E) (hx : 3 ≤ x) (hr : x%5 = 3) :
    Free 2 3 (hit E) x ↔ ¬ Twice E (x-3) ∧ ¬ Twice E (x+2) := by
  unfold Free
  rw [one _ (by omega),show x-2-1 = x-3 by omega]
  constructor
  · refine fun a => ⟨a.1,?_⟩
    rintro ⟨d,e⟩
    apply a.2.2.1 (by omega)
    rw [four _ (by omega),show x/2+1 = (x+2)/2 by omega]
    exact e
  · rintro ⟨a,b⟩
    refine ⟨a,no_five _ (by omega),?_,?_⟩
    · intro d f
      apply b
      rw [four _ (by omega),show x/2+1 = (x+2)/2 by omega] at f
      exact ⟨by omega,f⟩
    · intro d f
      rw [one _ (by omega)] at f
      have := f.1
      apply a
      refine ⟨by omega,?_⟩
      rw [show (x-3)/2 = 3*((x/3-1)/2) by omega]
      exact h.next _ f.2

private theorem Family.free_four (h : Family E) (hx : 3 ≤ x) (hr : x%5 = 4) :
    Free 2 3 (hit E) x ↔ E (x+1) := by
  constructor
  · rintro ⟨a,_,b,_⟩
    rw [two _ (by omega),show x-2+3 = x+1 by omega] at a
    apply Classical.byContradiction
    intro miss
    apply a
    refine ⟨?_,?_,miss⟩
    · intro p
      have := h.shape _ p
      apply b (by omega)
      rw [two _ (by omega)]
      refine ⟨?_,?_,fun e => by have := h.shape _ e; omega⟩
      · intro e
        apply h.noDouble _ e
        rwa [show 2*(x/2-2) = x-2-2 by omega]
      · rintro ⟨_,e⟩
        apply h.eight _ e
        rwa [show 8*((x/2-2)/4) = x-2-2 by omega]
    · intro p
      have := h.cshape p
      apply b (by omega)
      rw [two _ (by omega)]
      refine ⟨?_,?_,fun e => by have := h.shape _ e; omega⟩
      · rw [show x/2-2 = 2*((x-2-2)/4) by omega]
        exact h.noDouble _ p.2
      · rintro ⟨_,e⟩
        apply h.noDouble _ e
        rw [show 2*((x/2-2)/4) = (x-2-2)/4 by omega]
        exact p.2
  · intro e
    have := h.shape _ e
    refine ⟨?_,?_,fun he => by omega,fun ht => by omega⟩
    · rw [two _ (by omega),show x-2+3 = x+1 by omega]
      exact fun a => a.2.2 e
    · rw [one _ (by omega)]
      exact fun b => h.ab e b (by omega) (by omega)

theorem Family.response (h : Family E) : Response 2 3 (hit E) (dropAt E) := by
  constructor
  · intro x hx
    by_cases hr : x%5 = 2
    · rw [two _ hr,free_two _ hx hr]
      unfold dropAt Birth
      refine ⟨fun a => ⟨⟨a.1,a.2.1,?_⟩,fun d => a.2.2 d.1⟩,fun a => ⟨a.1.1,a.1.2.1,?_⟩⟩
      · intro d e
        apply a.2.2
        have f := h.next _ e
        rwa [show 3*((x+3)/3) = x+3 by omega] at f
      · intro e
        have := h.shape _ e
        exact a.2 ⟨e,a.1.2.2 (by omega)⟩
    have nd : ¬ dropAt E x := fun e => by have := h.shape _ e.1; omega
    rw [and_iff_left nd]
    have rs : x%5 = 0 ∨ x%5 = 1 ∨ x%5 = 3 ∨ x%5 = 4 := by omega
    rcases rs with r | r | r | r
    · exact iff_of_false (no_five _ r) (h.zero hx r)
    · exact (one _ r).trans (h.free_one hx r).symm
    · exact (three _ r).trans (h.free_three hx r).symm
    · exact (four _ r).trans (h.free_four hx r).symm
  · rintro x ⟨e,first⟩
    have := h.shape _ e
    refine ⟨by omega,(free_two _ (by omega) (by omega)).mpr ⟨?_,?_,fun _ => first⟩⟩
    · intro b
      have := h.shape _ b
      omega
    · intro b
      have := h.cshape b
      omega

end IMark.Long.SparseWaves.Triple
