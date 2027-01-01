import IMark.Research.SparseWaves

/-!
# Independent interventions for subtractions 1 and 4

Start from the Boolean seed 0100. For each chosen centre x congruent
to 165 modulo 180, change the mex at x−6 from zero to one. All later
divisions read the altered play. The outcome changes on exactly three
offsets from x·3^j and one offset from its double.
-/

namespace IMark.Long.SparseWaves.Four

variable {E S : Nat → Prop} {x : Nat}

structure Family (E : Nat → Prop) : Prop where
  shape : ∀ x, E x → x%180 = 45 ∨ x%180 = 135 ∨ x%180 = 165
  next : ∀ x, E x → E (3*x)

def hit (E : Nat → Prop) (x : Nat) : Prop :=
  (x%5 = 1 ∧ ¬ Twice E (x+4)) ∨ (x%5 = 3 ∧ E (x+2)) ∨
    (x%5 = 4 ∧ ¬ E (x+1) ∧ ¬ E (x+6))

def dropAt (E : Nat → Prop) (x : Nat) := Birth E (x+6)

theorem no_five (E : Nat → Prop) (hx : x%5 = 0) : ¬ hit E x := by
  unfold hit
  omega

private theorem no_two (E : Nat → Prop) (hx : x%5 = 2) : ¬ hit E x := by
  unfold hit
  omega

private theorem one (E : Nat → Prop) (hx : x%5 = 1) :
    hit E x ↔ ¬ Twice E (x+4) := by simp [hit,hx]

private theorem three (E : Nat → Prop) (hx : x%5 = 3) :
    hit E x ↔ E (x+2) := by simp [hit,hx]

private theorem four (E : Nat → Prop) (hx : x%5 = 4) :
    hit E x ↔ ¬ E (x+1) ∧ ¬ E (x+6) := by simp [hit,hx]

theorem Family.support (h : Family E) (e : E x) : 15 ∣ x ∧ ¬ 2 ∣ x ∧ 45 ≤ x := by
  have := h.shape x e
  omega

private theorem Family.zero (h : Family E) (hx : 4 ≤ x) (hr : x%5 = 0) :
    ¬ Free 1 4 (hit E) x := by
  rintro ⟨a,b,_⟩
  rw [four _ (by omega),show x-1+1 = x by omega] at a
  rw [one _ (by omega),show x-4+4 = x by omega,Classical.not_not] at b
  obtain ⟨h₂,e⟩ := b
  have := h.support e
  exact a ⟨fun f => (h.support f).2.1 h₂,fun f => by have := h.support f; omega⟩

private theorem free_one (E : Nat → Prop) (hx : 4 ≤ x) (hr : x%5 = 1) :
    Free 1 4 (hit E) x ↔ ¬ Twice E (x+4) := by
  constructor
  · rintro ⟨_,_,a,_⟩ ⟨he,e⟩
    apply a (by omega)
    rw [three _ (by omega),show x/2+2 = (x+4)/2 by omega]
    exact e
  · intro hn
    refine ⟨no_five _ (by omega),no_two _ (by omega),?_,fun ht => no_two _ (by omega)⟩
    intro he ep
    apply hn
    rw [three _ (by omega),show x/2+2 = (x+4)/2 by omega] at ep
    exact ⟨by omega,ep⟩

private theorem Family.two (h : Family E) (hx : 4 ≤ x) (hr : x%5 = 2) :
    ¬ Free 1 4 (hit E) x := by
  rintro ⟨a,_,_,b⟩
  rw [one _ (by omega),Classical.not_not] at a
  obtain ⟨_,e⟩ := a
  have hs := h.shape _ e
  apply b (by omega)
  rw [four _ (by omega)]
  constructor <;> intro y <;> have := h.support y <;> omega

private theorem Family.free_three (h : Family E) (hx : 4 ≤ x) (hr : x%5 = 3) :
    Free 1 4 (hit E) x ↔ E (x+2) := by
  constructor
  · rintro ⟨_,a,_,b⟩
    rw [four _ (by omega),show x-4+6 = x+2 by omega] at a
    apply Classical.byContradiction
    intro miss
    have e : E (x-4+1) := Classical.byContradiction (fun none => a ⟨none,miss⟩)
    have hs := h.shape _ e
    apply b (by omega)
    rw [one _ (by omega)]
    rintro ⟨_,y⟩
    have := h.support y
    omega
  · intro e
    have := h.support e
    refine ⟨no_two _ (by omega),?_,fun he => by omega,fun ht => by omega⟩
    rw [four _ (by omega),show x-4+6 = x+2 by omega]
    exact fun a => a.2 e

private theorem free_four (E : Nat → Prop) (hx : 4 ≤ x) (hr : x%5 = 4) :
    Free 1 4 (hit E) x ↔ ¬ E (x+1) ∧ (3 ∣ x → ¬ E ((x+6)/3)) := by
  unfold Free
  rw [three _ (by omega),show x-1+2 = x+1 by omega]
  have q (ht : 3 ∣ x) : hit E (x/3) ↔ E ((x+6)/3) := by
    rw [three _ (by omega),show x/3+2 = (x+6)/3 by omega]
  exact ⟨fun h => ⟨h.1,fun t e => h.2.2.2 t ((q t).mpr e)⟩,
    fun h => ⟨h.1,no_five _ (by omega),fun he => no_two _ (by omega),
      fun t e => h.2 t ((q t).mp e)⟩⟩

theorem Family.response (h : Family E) : Response 1 4 (hit E) (dropAt E) := by
  constructor
  · intro x hx
    by_cases hr : x%5 = 4
    · rw [four _ hr,free_four _ hx hr]
      unfold dropAt Birth
      refine ⟨fun a => ⟨⟨a.1,?_⟩,fun d => a.2 d.1⟩,fun a => ⟨a.1.1,?_⟩⟩
      · intro d e
        apply a.2
        have f := h.next _ e
        rwa [show 3*((x+6)/3) = x+6 by omega] at f
      · intro e
        have := h.support e
        exact a.2 ⟨e,a.1.2 (by omega)⟩
    have nd : ¬ dropAt E x := fun e => by have := h.support e.1; omega
    rw [and_iff_left nd]
    have rs : x%5 = 0 ∨ x%5 = 1 ∨ x%5 = 2 ∨ x%5 = 3 := by omega
    rcases rs with r | r | r | r
    · exact iff_of_false (no_five _ r) (h.zero hx r)
    · exact (one _ r).trans (free_one _ hx r).symm
    · exact iff_of_false (no_two _ r) (h.two hx r)
    · exact (three _ r).trans (h.free_three hx r).symm
  · rintro x ⟨e,first⟩
    have := h.support e
    refine ⟨by omega,(free_four _ (by omega) (by omega)).mpr ⟨?_,fun _ => first⟩⟩
    intro b
    have := h.support b
    omega

theorem rays (hs : ∀ x, S x → x%180 = 165) : Family (Rays S) := by
  refine ⟨?_,fun _ e => Rays.next e⟩
  rintro _ ⟨m,j,h,rfl⟩
  have hm := hs m h
  induction j with
  | zero => simp; omega
  | succ j ih => rw [Nat.pow_succ',Nat.mul_assoc]; omega

theorem drops (hs : ∀ x, S x → x%180 = 165) (x : Nat) :
    dropAt (Rays S) x ↔ S (x+6) := by
  refine ⟨Rays.origin,fun h => ⟨Rays.first h,?_⟩⟩
  intro p
  have h₁ := hs _ h
  have h₂ := (rays hs).support p
  omega

end IMark.Long.SparseWaves.Four
