import IMark.Research.Neighbours23LLR

/-!
# Reduction of mixed rectangles to two alternatives

A rectangle is tested at the two subtraction options of each centre.
At arbitrary depths either the left neighbour appears throughout
arbitrarily deep patches, or arbitrary squares can be chosen with
one side per horizontal row and no two adjacent left rows.
-/

namespace IMark.Long.Neighbours23

open GrowthSquare (place up_two up_three divide)

variable {x w B k j a : Nat} {r : Bool}

def LeftRow (x j : Nat) : Prop := Z (place x 0 j-1)

def Isolated (x B : Nat) : Prop :=
  ∀ j, j < B → LeftRow x j → ¬ LeftRow x (j+1)

def DeepBlocked : Prop := ∀ k, ∃ x, 0 < x ∧ Rectangle x k k

def DeepIsolated : Prop := ∀ k, ∃ x, Striped x k k ∧ Isolated x k

theorem third_shift (x a i j : Nat) : place (place x 0 a) i j = place x i (a+j) := by
  unfold place
  rw [Nat.pow_add 3 a j,Nat.pow_zero,Nat.one_mul]
  ac_rfl

theorem Striped.shift (h : Striped x w B) (hw : k ≤ w) (room : a+k ≤ B) :
    Striped (place x 0 a) k k := by
  have big := h.large
  have lo : x ≤ place x 0 a :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  refine ⟨by omega,Nat.dvd_mul_left_of_dvd h.dvd _,?_,?_⟩
  · intro i j hi hj
    rw [third_shift]
    exact h.cells _ _ (by omega) (by omega)
  · intro i j hi hj
    rw [third_shift,third_shift]
    exact h.same _ _ (by omega) (by omega)

private theorem Striped.previous (h : Striped x w B) (hw : 7 ≤ w)
    (lo : 1 ≤ a) (room : a+3 ≤ B)
    (first : LeftRow x (a+3)) (second : LeftRow x (a+2)) : LeftRow x (a+1) := by
  have large : 25 ≤ place x 0 a := by
    have bound : 3 ≤ 3^a := Nat.pow_le_pow_right (by decide : 0 < 3) lo
    have := Nat.mul_le_mul bound h.large
    unfold place
    rw [Nat.pow_zero,Nat.one_mul]
    omega
  have cells : Rectangle (place x 0 a) 7 3 := by
    intro i j hi hj
    rw [third_shift]
    exact h.cells _ _ (by omega) (by omega)
  have force := left_left _ large cells
    (fun i hi => by rw [third_shift]; exact (h.same _ _ (by omega) (by omega)).mpr first)
    (fun i hi => by rw [third_shift]; exact (h.same _ _ (by omega) (by omega)).mpr second)
  obtain ⟨i,hi,on⟩ := force
  rw [third_shift] at on
  exact (h.same i (a+1) (by omega) (by omega)).mp on

/-- All intervening rows inherit the left side until row two. -/
theorem Striped.down (h : Striped x w B) (hw : 7 ≤ w) (room : j+1 ≤ B)
    (left : LeftRow x j) (next : LeftRow x (j+1)) :
    ∀ b, 2 ≤ b → b ≤ j+1 → LeftRow x b := by
  induction j with
  | zero => intro b lo hi; omega
  | succ j ih =>
    intro b lo hi
    by_cases e : b = j+1+1
    · rwa [e]
    by_cases e' : b = j+1
    · rwa [e']
    have prior := h.previous (a := j-1) hw (by omega) (by omega)
      (by rwa [show j-1+3 = j+1+1 by omega])
      (by rwa [show j-1+2 = j+1 by omega])
    rw [show j-1+1 = j by omega] at prior
    exact ih (by omega) prior left b lo (by omega)

private theorem Striped.left_patch (h : Striped x w B) (hw : k ≤ w) (room : k+2 ≤ B)
    (on : ∀ b, 2 ≤ b → b ≤ k+2 → LeftRow x b) :
    ∃ y, Patch false y k := by
  let z := place x 0 2
  have pos := GrowthSquare.pos (show 0 < x by have := h.large; omega) 0 2
  refine ⟨place z k k,GrowthSquare.pos pos _ _,?_,?_⟩
  · unfold place
    rw [← Nat.mul_pow]
    exact Nat.dvd_mul_right _ _
  · intro i j ij
    rw [divide z (by omega) (by omega)]
    unfold z
    rw [third_shift]
    exact (h.same (k-i) (2+(k-j)) (by omega) (by omega)).mpr (on _ (by omega) (by omega))

theorem Deep.blocked (h : Deep r) : DeepBlocked := by
  intro k
  obtain ⟨y,p⟩ := h (2*k+3)
  obtain ⟨x,rfl⟩ := (p.trim (m := k) (by omega)).dvd
  have pos : 0 < x := Nat.pos_of_mul_pos_left p.pos
  refine ⟨x,pos,?_⟩
  intro i j hi hj
  have child := p.below (i := k-i) (j := k-j) (L := 0+3) (by omega)
  have eq : 6^k*x = place x k k := by unfold place; rw [← Nat.mul_pow]
  rw [eq,divide _ (Nat.sub_le _ _) (Nat.sub_le _ _),Nat.sub_sub_self hi,
    Nat.sub_sub_self hj] at child
  exact ⟨child.blocked.2,child.blocked.1⟩

/-- The dichotomy costs a linear number of horizontal columns per
vertical level. It asserts neither of the alternatives unconditionally. -/
theorem blocked_iff : DeepBlocked ↔ Deep false ∨ DeepIsolated := by
  constructor
  · intro all
    by_cases patches : Deep false
    · exact .inl patches
    right
    obtain ⟨m,miss⟩ := Classical.not_forall.mp patches
    intro k
    let w := m+k+7
    let b := m+2+k
    obtain ⟨x,hx,big⟩ := all (((b+2)*w+2)+(b+2))
    have rect : Rectangle x ((b+2)*w+2) (b+2) :=
      fun i j hi hj => big i j (by omega) (by omega)
    obtain ⟨y,stripe⟩ := rect.strip hx
    refine ⟨place y 0 (m+2),stripe.shift (by unfold w; omega) (by unfold b; omega),?_⟩
    intro j hj p q
    unfold LeftRow at p q
    rw [third_shift] at p q
    have down := stripe.down (j := m+2+j) (by unfold w; omega) (by unfold b; omega) p q
    exact miss (stripe.left_patch (by unfold w; omega) (by unfold b; omega)
      (fun t lo hi => down t lo (by omega)))
  · rintro (h|h)
    · exact h.blocked
    · intro k
      obtain ⟨x,p,_⟩ := h k
      exact ⟨x,by have := p.large; omega,p.cells⟩

end IMark.Long.Neighbours23
