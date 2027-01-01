import IMark.Research.WaitProductTable

/-!
# Adding the two endpoints while reading the low digits

For a pair (a,c), accumulate products on [a+w,a+c+u), where u ≤ w.
The two choices u=w and u=w-1 give the deadline and its predecessor.
After j digits, only the two carries and the interval table are kept.
The final high parts need no additional padding step.
-/

namespace IMark.Driven.Joint.Carry

open Blocks

variable {b N M w u P a c : Nat} (T : Driver b N M) (hb : 1 < b)

abbrev State (N M w : Nat) := Fin (w+2) × Fin (w+2) × Table N M

def catalogue (N M w : Nat) : Catalogue (State N M w) :=
  (Catalogue.fin _).prod ((Catalogue.fin _).prod (tableCatalogue N M))

def first (zero : Endo M) (w u : Nat) (hu : u ≤ w) : State N M w :=
  (⟨w, by omega⟩,⟨u, by omega⟩,Blocks.first T zero)

include hb in
private theorem small {x : Nat} (hx : x ≤ 2*(b-1)+w+1) : x/b < w+2 := by
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
  rw [Nat.add_mul]
  have := Nat.le_mul_of_pos_right w (show 0 < b by omega)
  omega

def step (d : Letter b) (q : State N M w) : State N M w :=
  let x := d.1.val+q.1.val
  let y := d.1.val+d.2.val+q.2.1.val
  let next : Letter b := (⟨x%b, Nat.mod_lt _ (by omega)⟩, ⟨y%b, Nat.mod_lt _ (by omega)⟩)
  (⟨x/b,small hb (by unfold x; omega)⟩,⟨y/b,small hb (by unfold y; omega)⟩,
    grow T next q.2.2)

def output (q : State N M w) : Endo M :=
  finish T hb q.2.2 q.1.val q.2.1.val

def run (zero : Endo M) (w u : Nat) (hu : u ≤ w) (ds : List (Letter b)) : State N M w :=
  ds.foldr (step T hb) (first T zero w u hu)

def Correct (F : Nat → Endo M) (P a c u : Nat) (q : State N M w) : Prop :=
  ∃ l h, l < P ∧ h < P ∧ a+w = P*q.1.val+l ∧ a+c+u = P*q.2.1.val+h ∧
    Accurate T hb F P l h q.2.2

variable {F : Nat → Endo M}

theorem first_correct (read : T.Reads hb F) (hu : u ≤ w) :
    Correct T hb F 1 0 0 u (first T (F 0) w u hu) := by
  refine ⟨0,0,Nat.zero_lt_one,Nat.zero_lt_one,?_,?_,first_accurate T hb read⟩ <;>
    simp [first]

private theorem digit_lt {d l : Nat} (hd : d < b) (hl : l < P) :
    P*d+l < P*b := by
  have h := Nat.mul_le_mul_left P (show d+1 ≤ b from hd)
  rw [Nat.mul_succ] at h
  omega

private theorem split_sum (P x l b : Nat) :
    P*x+l = P*b*(x/b)+(P*(x%b)+l) := by
  rw [Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add,Nat.div_add_mod]

theorem step_correct {q : State N M w} (ok : Correct T hb F P a c u q) (d : Letter b) :
    Correct T hb F (P*b) (P*d.1.val+a) (P*d.2.val+c) u (step T hb d q) := by
  obtain ⟨l,h,ll,hh,low,high,table⟩ := ok
  let x := d.1.val+q.1.val
  let y := d.1.val+d.2.val+q.2.1.val
  let next : Letter b := (⟨x%b,Nat.mod_lt _ (by omega)⟩, ⟨y%b,Nat.mod_lt _ (by omega)⟩)
  refine ⟨P*next.1.val+l,P*next.2.val+h,
    digit_lt next.1.isLt ll,digit_lt next.2.isLt hh,?_,?_,grow_accurate T hb table ll hh next⟩
  · exact Eq.trans (show P*d.1.val+a+w = P*x+l by unfold x;rw [Nat.mul_add];omega)
      (split_sum P x l b)
  · exact Eq.trans (show P*d.1.val+a+(P*d.2.val+c)+u = P*y+h by
      unfold y;rw [Nat.mul_add,Nat.mul_add];omega) (split_sum P y h b)

theorem run_correct (read : T.Reads hb F) (hu : u ≤ w) (ds : List (Letter b)) :
    Correct T hb F (b^ds.length) (fst ds) (snd ds) u (run T hb (F 0) w u hu ds) := by
  induction ds with
  | nil => exact first_correct T hb read hu
  | cons d ds ih =>
    rw [left_cons,right_cons,List.length_cons,Nat.pow_succ]
    exact step_correct T hb ih d

theorem output_correct {q : State N M w} (ok : Correct T hb F P a c u q) :
    output T hb q = steps F (a+w) (a+c+u-(a+w)) := by
  obtain ⟨l,h,ll,hh,low,high,table⟩ := ok
  rw [high,low]
  exact finish_accurate T hb table ll hh _ _

theorem output_run (read : T.Reads hb F) (hu : u ≤ w) (ds : List (Letter b)) :
    output T hb (run T hb (F 0) w u hu ds) =
      steps F (fst ds+w) (fst ds+snd ds+u-(fst ds+w)) :=
  output_correct T hb (run_correct T hb read hu ds)

end IMark.Driven.Joint.Carry
