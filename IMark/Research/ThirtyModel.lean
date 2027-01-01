import IMark.Research.ThirtyClause
import IMark.Research.Tracks

/-!
# From actual periodic heaps to the finite premises

The hypothesis folds a low score only at the root. All other
cells are interpreted by their true values, including the cells
near the outer boundary of the quotient grid.
-/

namespace IMark.Long.ThirtyPattern

open Rank.Transfer.Check

def Matches (u v a q : Nat) : Prop :=
  ∀ t, t < 30 → (value u v (1296*a+t) = 0 ↔ pattern u v q t = true)

def Free (u v a q : Nat) : Prop :=
  ∀ i, i < 260 → 0 ∉ divValues u v (1296*a+step u q i)

structure Board (u v L a : Nat) : Prop where
  hu : 0 < u
  hv : u < v
  h5 : u+v = 5
  layers : L = 1 ∨ L = 2
  fold : ∀ l, l < L → ∀ t, t < width L →
    (value u v (1296*a+t%30) = l ↔ value u v (1296*a+t) = l)
  failure : ∀ q, q < limit L → Matches u v a q → L = 1 ∧ q < 5 ∧ ¬Free u v a q

namespace Board

variable {u v L a r t l i q n : Nat} (w : Board u v L a)

def coeff (r : Nat) := 1296 / (2^(r/4) * 3^(r%4))
def heap (a r t : Nat) := coeff r * a + t

def env (u v L a n : Nat) :=
  let k := (n-1)/width L
  decide (value u v (heap a (k%16) ((n-1)%width L)) = k/16)

@[simp] theorem base (a t : Nat) : heap a 0 t = 1296*a+t := rfl

private theorem half (hr : r < 12) : coeff r*a = 2*(coeff (r+4)*a) := by
  have h : ∀ i : Fin 12, coeff i.val = 2*coeff (i.val+4) := by decide +kernel
  rw [h ⟨r,hr⟩,Nat.mul_assoc]

private theorem third (hr : r < 16) (hh : r%4 < 3) :
    coeff r*a = 3*(coeff (r+1)*a) := by
  have h : ∀ i : Fin 16, i.val%4 < 3 → coeff i.val = 3*coeff (i.val+1) :=
    by decide +kernel
  rw [h ⟨r,hr⟩ hh,Nat.mul_assoc]

private theorem align (hr : r < 16) : 6 ∣ coeff r*a := by
  have h : ∀ i : Fin 16, 6 ∣ coeff i.val := by decide +kernel
  exact Nat.dvd_mul_right_of_dvd (h ⟨r,hr⟩) _

include w in
private theorem read (hr : r < 16) (ht : t < width L) (hl : l < L) :
    env u v L a (atom L r t l) = true ↔ value u v (heap a r t) = l := by
  let j := if r = 0 then t%30 else t
  have hj : j < width L := by
    have : 30 ≤ width L := by unfold width; split <;> omega
    unfold j
    split <;> omega
  have first : (atom L r t l - 1)/width L = 16*l+r := by
    unfold atom
    change (1+width L*(16*l+r)+j-1)/width L = 16*l+r
    have := w.layers
    unfold width at *
    split <;> split at hj <;> omega
  have second : (atom L r t l - 1)%width L = j := by
    unfold atom
    change (1+width L*(16*l+r)+j-1)%width L = j
    unfold width at *
    split <;> split at hj <;> omega
  simp only [env,first,second,show (16*l+r)%16 = r by omega,
    show (16*l+r)/16 = l by omega,decide_eq_true_eq]
  by_cases top : r = 0
  · subst r
    simp only [j,↓reduceIte,base]
    exact w.fold _ hl _ ht
  simp [j,top]

private theorem quotient {d : Nat} (hd : d = 2 ∨ d = 3)
    (hp : 0 < n) (div : d ∣ n) (h : value u v (n/d) = l) :
    l ∈ divValues u v n := by
  exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨d,by simp [hd],by omega,by omega,div,rfl⟩,h⟩

private theorem options (hp : 0 < n) : l ∈ divValues u v n ↔
    (2 ∣ n ∧ value u v (n/2) = l) ∨ (3 ∣ n ∧ value u v (n/3) = l) := by
  constructor
  · intro h
    obtain ⟨x,hx,hv⟩ := List.mem_map.mp h
    obtain ⟨d,hd,_,_,dv,rfl⟩ := mem_divisions.mp hx
    simp at hd
    rcases hd with rfl | rfl
    · exact .inl ⟨dv,hv⟩
    exact .inr ⟨dv,hv⟩
  rintro (⟨h,x⟩ | ⟨h,x⟩)
  · exact quotient (.inl rfl) hp h x
  exact quotient (.inr rfl) hp h x

private theorem mex_rule (xs : List Nat) :
    mex xs = l ↔ ¬mex xs < l ∧ l ∉ xs := by
  constructor
  · rintro rfl
    exact ⟨Nat.lt_irrefl _,mex_not_mem _⟩
  rintro ⟨h,miss⟩
  apply Nat.le_antisymm _ (by omega)
  exact Nat.le_of_not_gt fun lt => miss (mem_of_lt_mex lt)

include w in
private theorem step_rule (hr : r < 16) (ht : 4 ≤ t) (hl : l < L) :
    value u v (heap a r t) = l ↔
    value u v (heap a r (t-u)) ≠ l ∧ value u v (heap a r (t-v)) ≠ l ∧
    ¬ (t%2 = 0 ∧ value u v (heap a r t/2) = l) ∧
    ¬ (t%3 = 0 ∧ value u v (heap a r t/3) = l) ∧
    ¬ (l = 1 ∧ value u v (heap a r t) = 0) := by
  have h5 := w.h5
  have hv := w.hv
  have hu := w.hu
  have high : v ≤ heap a r t := by unfold heap;omega
  have move := real_follows hu hv 0 (heap a r t) (by omega)
  have rule := mex_rule (l := l)
    (value u v (heap a r t-v) :: value u v (heap a r t-u) :: divValues u v (heap a r t))
  rw [← move,show heap a r t-v = heap a r (t-v) by unfold heap;omega,
    show heap a r t-u = heap a r (t-u) by unfold heap;omega] at rule
  have ha := align (a := a) hr
  have two : 2 ∣ heap a r t ↔ t%2 = 0 := by unfold heap;omega
  have three : 3 ∣ heap a r t ↔ t%3 = 0 := by unfold heap;omega
  simp only [List.mem_cons,options (show 0 < heap a r t by omega),two,three] at rule
  have := w.layers
  omega

include w in
private theorem clause_ok (hr : r < 16) (hl : l < L) (t j : Nat) :
    Holds (env u v L a) (clause L r t l j u v) := by
  unfold clause
  split
  · exact holds_top
  rename_i h
  dsimp only
  have ht : t < width L := by omega
  have hl0 : 0 < L := by omega
  have rz := w.read hr ht hl
  have rp := w.read hr (show t-u < width L by omega) hl
  have rq := w.read hr (show t-v < width L by omega) hl
  have rb := w.read hr ht hl0
  have rule := w.step_rule hr (show 4 ≤ t by omega) hl
  have rx (ht' : t%2 = 0) (ok : r < 12) :
      env u v L a (atom L (r+4) (t/2) l) = true ↔ value u v (heap a r t/2) = l := by
    rw [w.read (by omega) (by omega) hl]
    have half' := half (a := a) ok
    rw [show heap a (r+4) (t/2) = heap a r t/2 by unfold heap;omega]
  have ry (ht' : t%3 = 0) (ok : r%4 < 3) :
      env u v L a (atom L (r+1) (t/3) l) = true ↔ value u v (heap a r t/3) = l := by
    rw [w.read (by omega) (by omega) hl]
    have third' := third (a := a) hr ok
    rw [show heap a (r+1) (t/3) = heap a r t/3 by unfold heap;omega]
  split
  · split
    · exact holds_top
    rename_i edge
    simp only [holds_union,holds_pos,rz,rp,rq]
    apply Classical.byContradiction
    intro nope
    have neg : value u v (heap a r t) ≠ l := fun z => nope (.inl (.inl (.inl (.inl (.inl z)))))
    apply neg
    refine rule.mpr ⟨fun z => nope (.inl (.inl (.inl (.inl (.inr z))))),
      fun z => nope (.inl (.inl (.inl (.inr z)))),?_,?_,?_⟩
    · rintro ⟨ht',hit⟩
      apply nope
      refine .inl (.inl (.inr ?_))
      rw [ite_eq_left ht',holds_pos,rx ht' (by omega)]
      exact hit
    · rintro ⟨ht',hit⟩
      apply nope
      refine .inl (.inr ?_)
      rw [ite_eq_left ht',holds_pos,ry ht' (by omega)]
      exact hit
    · rintro ⟨l1,hit⟩
      apply nope
      refine .inr ?_
      rw [ite_eq_left l1,holds_pos,rb]
      exact hit
  split
  · simp only [holds_union,holds_neg,Bool.eq_false_iff]
    grind
  split
  · simp only [holds_union,holds_neg,Bool.eq_false_iff]
    grind
  split
  · rename_i h₂
    simp only [holds_union,holds_neg,Bool.eq_false_iff]
    grind
  split
  · rename_i h₃
    simp only [holds_union,holds_neg,Bool.eq_false_iff]
    grind
  split
  · simp only [holds_union,holds_neg,Bool.eq_false_iff]
    grind
  exact holds_top

include w in
private theorem wrong_ok (h : ¬ Matches u v a q) : Holds (env u v L a) (wrong u v L q 30) := by
  have size : 30 ≤ width L := by unfold width;split <;> omega
  have pos : 0 < L := by have := w.layers;omega
  apply Classical.byContradiction
  intro fail
  apply h
  intro t ht
  have pass (k : Nat) (small : t < k) : ¬ Holds (env u v L a) (wrong u v L q k) →
      (value u v (1296*a+t) = 0 ↔ pattern u v q t = true) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [wrong,holds_union]
      intro no
      by_cases e : t = k
      · subst k
        have read := w.read (by decide : 0 < 16) (show t < width L by omega) pos
        rw [base] at read
        split at no <;> simp only [holds_neg,holds_pos] at no <;> grind
      exact ih (by omega) (fun yes => no (.inl yes))
  exact pass _ ht fail

include w in
private theorem barred_ok (one : L = 1) (h : ¬Free u v a q) :
    Holds (env u v L a) (barred u L q 260) := by
  have wd : width L = 1440 := by simp [width,one]
  apply Classical.byContradiction
  intro fail
  apply h
  intro i hi present
  have t : step u q i < width L := by unfold step slot;omega
  have h0 : 0 < L := by omega
  have seed (k : Nat) (small : i < k) : Holds (env u v L a) (barred u L q k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [barred]
      dsimp only
      rw [holds_union,holds_union]
      by_cases e : i = k
      · subst k
        rcases Tracks.gate_cases present with ⟨dv,z⟩|⟨dv,z⟩
        · refine .inl (.inr ?_)
          rw [ite_eq_left (by omega),holds_pos,w.read (by decide) (by omega) h0]
          have eq := half (a := a) (by decide : 0 < 12)
          rw [show heap a 4 (step u q i/2) = (1296*a+step u q i)/2 by
            change 1296*a = 2*(coeff 4*a) at eq
            unfold heap;omega]
          exact z
        refine .inr ?_
        rw [ite_eq_left (by omega),holds_pos,w.read (by decide) (by omega) h0]
        have eq := third (a := a) (by decide : 0 < 16) (by decide)
        rw [show heap a 1 (step u q i/3) = (1296*a+step u q i)/3 by
          change 1296*a = 3*(coeff 1*a) at eq
          unfold heap;omega]
        exact z
      exact .inl (.inl (ih (by omega)))
  exact fail (seed _ hi)

include w in
private theorem exclude_ok (q : Nat) : Holds (env u v L a) (exclude u v L q) := by
  unfold exclude
  split
  · rename_i hq
    rw [holds_union]
    by_cases ok : Matches u v a q
    · obtain ⟨one,low,bad⟩ := w.failure q hq ok
      right
      rw [ite_eq_left ⟨one,low⟩]
      exact w.barred_ok one bad
    exact .inl (w.wrong_ok ok)
  exact holds_top

include w in
theorem satisfies (n : Nat) : Holds (env u v L a) (input u v L n) := by
  unfold input
  dsimp only
  split
  · exact w.clause_ok (by omega) (by omega) _ _
  split
  · exact w.exclude_ok _
  exact holds_top

end Board
end IMark.Long.ThirtyPattern
