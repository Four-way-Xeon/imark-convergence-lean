import IMark.Research.CascadeDefs

/-!
# Short empty intervals or a separated family

A block of four positions is tested at successive multiples of the
stride. Adjacent blocks have enough space between them to meet the
required separation. If a separated family is impossible, a block
is empty. These statements only use the predicate P.
-/

namespace IMark.Long.Cascade.Packing14

variable {P : Nat → Prop} {n k B h a x : Nat}

def width (k : Nat) := 100000000000004*k

def Start (P : Nat → Prop) (p : Nat) :=
  P p ∧ ∀ j, 1 ≤ j → j ≤ 4 → ¬ P (p-j)

theorem empty (no : ¬ Crowd P n k B) (scale : 3^h ≤ B)
    (fits : ∀ y, a ≤ y → y < a+width k → Near (3^h*y) n B) :
    ∃ t, a ≤ t ∧ t+4 ≤ a+width k ∧ ∀ y, t ≤ y → y < t+4 → ¬ P y := by
  apply Classical.byContradiction
  intro none
  have pick (i : Nat) : ∃ y, i < k →
      a+width i ≤ y ∧ y < a+width i+4 ∧ P y := by
    by_cases hi : i < k
    · apply Classical.byContradiction
      intro bad
      refine none ⟨a+width i,by omega,by unfold width; omega,?_⟩
      exact fun y lo up hit => bad ⟨y,fun _ => ⟨lo,up,hit⟩⟩
    exact ⟨0,fun e => (hi e).elim⟩
  obtain ⟨f,hf⟩ := Classical.skolem.mp pick
  refine no ⟨1,h,Or.inl rfl,scale,f,?_,?_⟩
  · intro i hi
    obtain ⟨lo,up,hit⟩ := hf i hi
    rw [Nat.one_mul]
    exact ⟨hit,fits (f i) (by omega) (by unfold width at *; omega)⟩
  intro i j ij jk
  have left := (hf i (by omega)).2.1
  have right := (hf j jk).1
  unfold width at left right
  omega

private theorem onset (gap : ∀ y, a ≤ y → y < a+4 → ¬ P y)
    (lo : a+4 ≤ x) (hit : P x) :
    ∃ p, a+4 ≤ p ∧ p ≤ x ∧ Start P p := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases first : ∀ j, 1 ≤ j → j ≤ 4 → ¬ P (x-j)
    · exact ⟨x,lo,Nat.le_refl _,hit,first⟩
    simp only [Classical.not_forall,Classical.not_not] at first
    obtain ⟨j,hj,uj,z⟩ := first
    have beyond : a+4 ≤ x-j := by
      apply Nat.le_of_not_gt
      exact fun h => gap _ (by omega) h z
    obtain ⟨p,left,right,e⟩ := ih (x-j) (by omega) beyond z
    exact ⟨p,left,by omega,e⟩

theorem start (no : ¬ Crowd P n k B) (scale : 3^h ≤ B) (large : width k ≤ x)
    (hit : P x) (fits : ∀ y, x ≤ y+width k → y ≤ x → Near (3^h*y) n B) :
    ∃ p, x ≤ p+width k ∧ p ≤ x ∧ Start P p := by
  obtain ⟨t,lo,up,gap⟩ := empty (a := x-width k) no scale
    (fun y l r => fits y (by omega) (by omega))
  obtain ⟨p,left,right,e⟩ := onset gap (by omega) hit
  exact ⟨p,by omega,right,e⟩

private theorem finish (hit : P n) (le : n < x) (miss : ¬ P x) :
    ∃ e, n ≤ e ∧ e < x ∧ P e ∧ ¬ P (e+1) := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases z : P x
    · exact ⟨x,by omega,by omega,z,miss⟩
    by_cases eq : n = x
    · exact (z (eq ▸ hit)).elim
    obtain ⟨e,l,r,first,last⟩ := ih (by omega) z
    exact ⟨e,l,by omega,first,last⟩

theorem stop (no : ¬ Crowd P n k B) (le : width k ≤ B) (big : 1 ≤ B) (hit : P n) :
    ∃ e, n ≤ e ∧ e < n+width k ∧ P e ∧ ¬ P (e+1) := by
  obtain ⟨t,lo,up,gap⟩ := empty (a := n+1) (h := 0) no big
    (fun y l r => by unfold Near; simp only [Nat.pow_zero,Nat.one_mul]; omega)
  obtain ⟨e,l,r,first,last⟩ := finish hit lo (gap t (by omega) (by omega))
  exact ⟨e,l,by omega,first,last⟩

end IMark.Long.Cascade.Packing14
