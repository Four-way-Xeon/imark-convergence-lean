import IMark.Research.WaitProductFinite
import IMark.Research.WaitProductWindow

/-!
# The bounded information needed for legal starting windows

The start is retained up to w and modulo the product of the divisors.
This reproduces the number of moves at every seed position, including
short heaps, collisions between moves and repeated divisors. The delay
is retained up to w+1 for the two consecutive waiting tests.
-/

namespace IMark.Driven.Joint

namespace Bounds

private theorem product_pos (D : List Nat) (h : ∀ d ∈ D, 1 < d) : 0 < D.prod := by
  induction D with
  | nil => exact Nat.zero_lt_one
  | cons d D ih =>
    rw [List.prod_cons]
    exact Nat.mul_pos (Nat.zero_lt_of_lt (h d (by simp)))
      (ih (fun e he => h e (by simp [he])))

private theorem divides {d : Nat} {D : List Nat} (h : d ∈ D) : d ∣ D.prod := by
  induction D with
  | nil => contradiction
  | cons e D ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact Nat.dvd_mul_right _ _
    exact Nat.dvd_mul_left_of_dvd (ih h) _

private theorem division_lengths {D : List Nat} {a a' : Nat} (ha : 0 < a) (ha' : 0 < a')
    (eq : ∀ d ∈ D, a % d = a' % d) :
    (divisions D a).length = (divisions D a').length := by
  induction D with
  | nil => rfl
  | cons d D ih =>
    have same := ih (fun e he => eq e (by simp [he]))
    have ed : d ∣ a ↔ d ∣ a' := by
      rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,eq d (by simp)]
    unfold divisions at same ⊢
    have legal : (1 < d ∧ 0 < a ∧ d ∣ a) ↔ (1 < d ∧ 0 < a' ∧ d ∣ a') := by
      simp [ha,ha',ed]
    by_cases yes : 1 < d ∧ 0 < a' ∧ d ∣ a'
    · simp only [List.filterMap_cons,legal,ite_eq_left yes]
      exact congrArg Nat.succ same
    simp only [List.filterMap_cons,legal,ite_eq_right yes]
    exact same

def cap (t n : Nat) : Fin (t+1) := ⟨min n t,Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem cap_advance {b : Nat} (hb : 1 < b) (t n d : Nat) :
    cap t (b*(cap t n).val+d) = cap t (b*n+d) := by
  apply Fin.ext
  change min (b * min n t + d) t = min (b*n+d) t
  by_cases small : n ≤ t
  · rw [Nat.min_eq_left small]
  rw [Nat.min_eq_right (show t ≤ n by omega)]
  have := Nat.le_mul_of_pos_left n (show 0 < b by omega)
  have := Nat.le_mul_of_pos_left t (show 0 < b by omega)
  omega

variable (R : Rules)

abbrev State := Fin (R.w+1) × Fin R.D.prod × Fin (R.w+2)

def catalogue : Catalogue (State R) :=
  (Catalogue.fin _).prod ((Catalogue.fin _).prod (Catalogue.fin _))

def describe (a c : Nat) : State R :=
  (cap R.w a, ⟨a % R.D.prod,Nat.mod_lt _ (product_pos _ R.divs)⟩,cap (R.w+1) c)

def advance {b : Nat} (q : State R) (d : Letter b) : State R :=
  (cap R.w (b*q.1.val+d.1.val),
    ⟨(b*q.2.1.val+d.1.val) % R.D.prod,Nat.mod_lt _ (product_pos _ R.divs)⟩,
    cap (R.w+1) (b*q.2.2.val+d.2.val))

theorem advance_describe {b : Nat} (hb : 1 < b) (a c : Nat) (d : Letter b) :
    advance R (describe R a c) d = describe R (b*a+d.1.val) (b*c+d.2.val) := by
  simp only [advance,describe,cap_advance hb]
  refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
  change (b*(a%R.D.prod)+d.1.val)%R.D.prod = (b*a+d.1.val)%R.D.prod
  rw [← Nat.mod_add_mod (b*(a%R.D.prod)),Nat.mul_mod_mod,Nat.mod_add_mod]

/-- A bounded substitute for the start. For long starts use the same
residue above the threshold at which all subtractions are legal. -/
def representative (q : State R) : Nat :=
  if q.1.val < R.w then q.1.val else q.2.1.val + R.D.prod*R.w

theorem move_lengths (a c i : Nat) :
    (R.moves (representative R (describe R a c)+i)).length = (R.moves (a+i)).length := by
  by_cases small : a < R.w
  · simp [representative,describe,cap,Nat.min_eq_left (Nat.le_of_lt small),small]
  let r := a % R.D.prod + R.D.prod*R.w
  have e : representative R (describe R a c) = r := by
    simp [representative,describe,cap,Nat.min_eq_right (show R.w ≤ a by omega),r]
  have hr : R.w ≤ r := by
    have := Nat.le_mul_of_pos_left R.w (product_pos _ R.divs)
    unfold r
    omega
  rw [e,R.all_moves (by omega),R.all_moves (by omega),
      List.length_append,List.length_append,List.length_map,List.length_map]
  apply congrArg (R.S.length + ·)
  have hw := R.positive
  apply division_lengths (by omega) (by omega)
  intro d hd
  have eq : r % R.D.prod = a % R.D.prod := by
    unfold r
    rw [Nat.add_mul_mod_self_left,Nat.mod_mod]
  have rep : r % d = a % d := by
    rw [← Nat.mod_mod_of_dvd r (divides hd),eq,Nat.mod_mod_of_dvd _ (divides hd)]
  rw [← Nat.mod_add_mod r,rep,Nat.mod_add_mod]

theorem merges_representative (a c : Nat) (U : Endo R.memories) :
    merges R (representative R (describe R a c)) U = true ↔ merges R a U = true := by
  simp only [merges_iff,seedOK_iff,move_lengths]

end Bounds

end IMark.Driven.Joint
