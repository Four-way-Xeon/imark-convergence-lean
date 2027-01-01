import IMark.Research.InversePaletteRows

/-!
# Exactly five inverse arrays with period five in every row

For each offset t, 6*t+25 is congruent to t modulo five and has no divisor
move. This gives the five-cycle subtraction equation. The two projection
constraints then determine how its phase changes between adjacent rows.
-/

namespace IMark.Long.Inverse.Quiet.Palette

open Rank

variable {u v r s t : Nat} {X : Plane}

def Repeats (X : Plane) := ∀ i j t, X i j (t+5) = X i j t

private theorem modFive (period : Repeats X) (i j : Int) (t : Nat) :
    X i j t = X i j (t%5) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases small : t < 5
    · rw [Nat.mod_eq_of_lt small]
    have e := period i j (t-5)
    rw [show t-5+5=t by omega] at e
    rw [e,ih (t-5) (by omega),show (t-5)%5=t%5 by omega]

private def five (a b c d e : Bool) (t : Nat) : Bool :=
  match t%5 with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private theorem table (g : Star u v) :
    ∀ a b c d e : Bool, let x := five a b c d e
      (∀ k : Fin 5, x k.val = !(x (k.val+u) || x (k.val+v))) →
      ∃ r : Fin 5, ∀ k : Fin 5, x k.val = ordinary u (k.val+delta r.val) := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel

private theorem row (g : Star u v) (h : Law u v X) (period : Repeats X) (i j : Int) :
    ∃ r : Fin 5, ∀ t, X i j t = ordinary u (t+delta r.val) := by
  let x := five (X i j 0) (X i j 1) (X i j 2) (X i j 3) (X i j 4)
  have picture (k l : Nat) (e : k%5=l%5) : X i j k = x l := by
    rw [modFive period i j k,e]
    unfold x five
    have cases : l%5=0 ∨ l%5=1 ∨ l%5=2 ∨ l%5=3 ∨ l%5=4 := by omega
    rcases cases with z|z|z|z|z <;> rw [z] <;> rfl
  have law (k : Fin 5) : x k.val = !(x (k.val+u) || x (k.val+v)) := by
    let n := 6*k.val+25
    have a := h i j n
    have b : ¬2 ∣ n := by unfold n; omega
    have c : ¬3 ∣ n := by unfold n; omega
    simp [Rule,gate,b,c] at a
    rw [← picture n k.val (by unfold n; omega),
      ← picture (n+u) (k.val+u) (by unfold n; omega),
      ← picture (n+v) (k.val+v) (by unfold n; omega)]
    simpa using a
  obtain ⟨r,matchRow⟩ := table g _ _ _ _ _ law
  refine ⟨r,?_⟩
  intro k
  have a : x (k%5) = ordinary u (k%5+delta r.val) :=
    matchRow ⟨k%5,by omega⟩
  rw [picture k (k%5) (by omega),a]
  simp only [ordinary,show (k%5+delta r.val)%5=(k+delta r.val)%5 by omega]

private theorem aligned (g : Star u v) (d : Nat) (hd : d = 2 ∨ d = 3) :
    ∀ a b : Fin 5,
      (∀ k : Fin 5, ordinary u (k.val+delta b.val) = true →
        ordinary u (d*k.val+delta a.val) = false) → b.val = (5-d)*a.val%5 := by
  rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases hd with rfl|rfl <;> decide +kernel

private theorem alignment (g : Star u v) (h : Law u v X)
    (R : Int → Int → Fin 5)
    (eq : ∀ i j t, X i j t = ordinary u (t+delta (R i j).val)) (i j : Int) :
    (R (i-1) j).val = 3*(R i j).val%5 ∧ (R i (j-1)).val = 2*(R i j).val%5 := by
  constructor
  · apply aligned g 2 (.inl rfl)
    intro k a
    rw [← eq] at a ⊢
    have b := h i j (2*k.val)
    simpa [Rule,gate,a,Nat.dvd_mul_right 2 k.val] using b
  apply aligned g 3 (.inr rfl)
  intro k a
  rw [← eq] at a ⊢
  have b := h i j (3*k.val)
  simpa [Rule,gate,a,Nat.dvd_mul_right 3 k.val] using b

private theorem zeros (g : Star u v) (h : Law u v X)
    (R : Int → Int → Fin 5)
    (eq : ∀ i j t, X i j t = ordinary u (t+delta (R i j).val)) (i j : Int) :
    (R i j).val = 0 ↔ (R 0 0).val = 0 := by
  have vert : (R 0 j).val = 0 ↔ (R 0 0).val = 0 := by
    apply spread (P := fun k => (R 0 k).val = 0 ↔ (R 0 0).val = 0) _ (Iff.rfl)
    intro k
    rw [(alignment g h R eq 0 k).2]
    omega
  apply spread (P := fun k => (R k j).val = 0 ↔ (R 0 0).val = 0) _ vert
  intro k
  rw [(alignment g h R eq k j).1]
  omega

theorem zero : grid u (shade 0) = standardGrid u := by
  funext i j t
  unfold grid standardGrid
  rw [show shade 0 i j = 0 by simp [shade]]
  change ordinary u (t+30) = ordinary u t
  simp only [ordinary,show (t+30)%5 = t%5 by omega]

theorem classified (g : Star u v) (h : Law u v X) (period : Repeats X) :
    ∃ r : Fin 5, X = grid u (shade r.val) := by
  obtain ⟨R,eq⟩ := Classical.skolem.mp
    (fun i => Classical.skolem.mp (fun j => row g h period i j))
  refine ⟨R 0 0,?_⟩
  by_cases e : (R 0 0).val = 0
  · funext i j t
    rw [eq,(zeros g h R eq i j).mpr e,e]
    simp [grid,shade]
  let f : Colour := fun i j => (R i j).val
  have a : Phase f := by
    refine ⟨?_,fun i j => (alignment g h R eq i j).1,
      fun i j => (alignment g h R eq i j).2⟩
    intro i j
    have z := zeros g h R eq i j
    unfold f
    omega
  have same : X = grid u f := funext fun i => funext fun j => funext (eq i j)
  rw [same,determine a]

theorem periodic (g : Star u v) (r : Fin 5) :
    Law u v (grid u (shade r.val)) ∧ Repeats (grid u (shade r.val)) := by
  constructor
  · by_cases e : r.val = 0
    · rw [e,zero]
      exact fun _ _ t => ordinary_rule g t
    exact (full g (phase _ (by omega) (by omega))).1
  intro i j t
  simp only [grid,ordinary]
  rw [show (t+5+delta (shade r.val i j))%5=(t+delta (shade r.val i j))%5 by omega]

theorem identify (g : Star u v) (a b : Fin 5)
    (e : grid u (shade a.val) = grid u (shade b.val)) : a = b := by
  have check : ∀ x y : Fin 5,
      (∀ t : Fin 5, grid u (shade x.val) 0 0 t.val = grid u (shade y.val) 0 0 t.val) →
      x = y := by
    rcases g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  exact check a b (fun _ => by rw [e])

theorem exactly_five (g : Star u v) :
    Law u v X ∧ Repeats X ↔ ∃ r : Fin 5, X = grid u (shade r.val) := by
  constructor
  · rintro ⟨h,k⟩
    exact classified g h k
  rintro ⟨r,rfl⟩
  exact periodic g r

theorem twin_periodic (g : Star u v) (h : Law u v X) (k : Repeats X) : Two u v X := by
  obtain ⟨r,rfl⟩ := classified g h k
  by_cases e : r.val = 0
  · rw [e,zero]
    exact two g (fun _ _ t => ordinary_rule g t) (five_standard g)
  exact twin g (phase _ (by omega) (by omega))

theorem translated (g : Star u v) (p : Phase R) (a : Real u v X)
    (miss : ∀ i j, ∃ B, ∀ t, B ≤ t → t%5 = R i j → X i j t = false) :
    Real u v (grid u R) := by
  obtain ⟨Y,b,move⟩ := recenter a
  have w : Avoid R Y := by
    intro i j
    obtain ⟨B,ok⟩ := miss i j
    obtain ⟨m,large,d,e⟩ := move.source i j (R i j) B
    exact e.symm.trans (ok _ (by omega) (by have := p.range i j;omega))
  rw [← classify g p (b.law g) w]
  exact b

theorem exclude (g : Star u v) (p : Phase R) (a : Real u v X)
    (miss : ∀ i j, ∃ B, ∀ t, B ≤ t → t%5 = R i j → X i j t = false) :
    ¬∃ c, PaperBound u v c :=
  (two_iff g).mpr ⟨_,translated g p a miss,twin g p⟩

end IMark.Long.Inverse.Quiet.Palette
