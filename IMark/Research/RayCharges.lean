import IMark.Research.RayRepresentatives

/-!
# Counting disjoint families of representatives

For the second game a nonterminal event has weight two. Its successor
at ratio four supplies at least two more units, and can be represented
by the same sample with two more powers of two on the left.
-/

namespace IMark.Long.OutcomeLoss.Direction

open Rank Density
open scoped Classical

variable {u v a b c q r U n k : Nat} {f : Nat → Nat}

def Samples (u v k : Nat) : Prop :=
  ∃ a : Nat, 50000000000000000 ≤ a ∧ ∃ f : Nat → Nat,
    (∀ i, i < k → a ≤ f i ∧ 100*f i ≤ 104*a ∧ extra u v (f i)) ∧
    (∀ i j, i < j → j < k → f i+10000000000000 ≤ f j)

noncomputable def part (f : Nat → Nat) (x U q : Nat) : Nat :=
  if Rep x (U*q) then f q else 0

private theorem mono {g : Nat → Nat} (h : ∀ q, f q ≤ g q) (a n : Nat) :
    total f a n ≤ total g a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (h _) (ih _)

private theorem subtract (f : Nat → Nat) (x U a n : Nat) :
    total f a n = total (part f x U) a n +
      total (fun q => f q-part f x U q) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have le : part f x U a ≤ f a := by unfold part; split <;> omega
    rw [total, total, total, ih]
    omega

private theorem disjoint_total {g : Nat → Nat} (a n U : Nat)
    (sep : ∀ i j, i < j → j < k → ∀ q, Rep (g i) (U*q) → Rep (g j) (U*q) → False)
    (cost : ∀ i, i < k → c ≤ total (part f (g i) U) a n) :
    c*k ≤ total f a n := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    let r q := f q - part f (g k) U q
    have h : c*k ≤ total r a n := by
      apply ih (fun i j ij hj => sep i j ij (by omega))
      intro i hi
      apply Nat.le_trans (cost i (by omega))
      apply mono
      intro q
      by_cases eq : Rep (g i) (U*q)
      · have no : ¬ Rep (g k) (U*q) := sep i k hi (by omega) q eq
        simp [r,part,eq,no]
      simp [part,eq]
    have full := cost k (by omega)
    have hh := subtract f (g k) U a n
    rw [Nat.mul_succ]
    unfold r at h
    omega

theorem Samples.bound (h : Samples u v k) (U : Nat)
    (fee : ∀ x, start ≤ x → extra u v x → c ≤ total (part f x U) b (2*b)) :
    c*k ≤ total f b (2*b) := by
  obtain ⟨a,ha,g,w,e⟩ := h
  apply disjoint_total (g := g) _ _ U
  · intro i j ij hj q li lj
    obtain ⟨si,bi,_⟩ := w i (by omega)
    obtain ⟨sj,bj,_⟩ := w j hj
    exact distinct ha si bi sj bj (e i j ij hj) li lj
  intro i hi
  obtain ⟨si,_,zi⟩ := w i hi
  exact fee _ (by unfold start; omega) zi

private theorem atom (f : Nat → Nat) (lo : a ≤ q) (hi : q < a+n) :
    f q ≤ total f a n := by
  rw [show n = q-a+(a+n-q-1+1) by omega,total_add,Nat.add_sub_of_le lo,total]
  omega

private theorem pair_aux (f : Nat → Nat) (lo : a ≤ q) (lt : q < r) (hi : r < a+n) :
    f q+f r ≤ total f a n := by
  rw [show n = r-a+(a+n-r) by omega, total_add, Nat.add_sub_of_le (by omega : a ≤ r)]
  exact Nat.add_le_add (atom f lo (by omega)) (atom f (Nat.le_refl _) (by omega))

private theorem pair (f : Nat → Nat) (lo : a ≤ q) (hi : q < a+n)
    (lo' : a ≤ r) (hi' : r < a+n) (ne : q ≠ r) : f q+f r ≤ total f a n := by
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · exact pair_aux f lo h hi'
  rw [Nat.add_comm]
  exact pair_aux f lo' h hi

theorem seeds14 (s : Samples 1 4 k) (h : Phase14.Tail.Law b) :
    k ≤ Phase14.Tail.seeds b := by
  suffices 1*k ≤ Phase14.Tail.seeds b by simpa using this
  apply s.bound 5
  intro x hx he
  obtain ⟨q,⟨lo,hi,ev⟩,p⟩ := detect (Or.inl ⟨rfl,rfl⟩) (source14 h) hx he
  apply Nat.le_trans _ (atom _ lo (by omega))
  have hit : Phase14.Tail.hit q = 1 := mark_iff.mpr ev
  simp only [part,ite_eq_left p.rep,hit,Nat.le_refl]

noncomputable def fee23 (q : Nat) : Nat :=
  2*(if Rays.event q then 1 else 0) + (if RayCounts.terminal q then 1 else 0)

private theorem fee_sum (b : Nat) :
    total fee23 b (2*b) =
    2*RayCounts.triples Rays.event b + RayCounts.triples RayCounts.terminal b := by
  suffices ∀ a n, total fee23 a n =
      2*total (fun i => if Rays.event i then 1 else 0) a n +
        total (fun i => if RayCounts.terminal i then 1 else 0) a n from this b (2*b)
  intro a n
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [total,total,total,ih]
    unfold fee23
    omega

private theorem different (pos : 0 < q) {t : Nat} (eq : 4*q = r*3^t) : q ≠ r := by
  rintro rfl
  rw [Nat.mul_comm] at eq
  have h := Nat.eq_of_mul_eq_mul_left pos eq
  by_cases e : 2 ≤ t
  · have := Nat.pow_le_pow_right (by decide : 0 < 3) e
    omega
  have : t = 0 ∨ t = 1 := by omega
  rcases this with rfl|rfl <;> simp at h

private theorem cost23 (h : Rays.Law b) (x : Nat) (hx : start ≤ x)
    (he : extra 2 3 x) : 3 ≤ total (part fee23 x 10) b (2*b) := by
  obtain ⟨q,⟨lo,hi,ev⟩,p⟩ := detect (Or.inr ⟨rfl,rfl⟩) (source23 h) hx he
  by_cases next : Rays.event (4*q)
  · obtain ⟨r,t,lo',hi',er,eq⟩ := (h.ray (by omega)).mp next
    have ne := different (Nat.lt_of_lt_of_le h.pos lo) eq
    apply Nat.le_trans _ (pair _ lo (by omega) lo' (by omega) ne)
    simp only [part,ite_eq_left p.rep,ite_eq_left (p.quad eq),fee23,ite_eq_left ev,ite_eq_left er]
    omega
  have last : RayCounts.terminal q := ⟨ev,next⟩
  apply Nat.le_trans _ (atom _ lo (by omega))
  simp [part,p.rep,fee23,ev,last]

theorem loss23 (s : Samples 2 3 k) (h : Rays.Law b) : 3*k ≤ RayCounts.loss b := by
  have h' := s.bound 10 (cost23 h)
  rw [fee_sum] at h'
  unfold RayCounts.loss
  omega

end IMark.Long.OutcomeLoss.Direction
