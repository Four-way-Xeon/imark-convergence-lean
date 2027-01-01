import IMark.Research.Transfer14BandPumpClause
import IMark.Research.ProtectedGrid

/-!
# Real division data with a free prediction on the top row

All subtractions and divisions in a frame refer to nonnegative heaps.
The index zero denotes the prediction started with nonzero entries.
A positive index records a putative rise between adjacent centres.
-/

namespace IMark.Long.Train.Pump

open Rank.Transfer.Check

def Patch (u v h : Nat) : Prop :=
  ∀ t, 45 ≤ t → t ≤ 360 → Slot u t → value u v (54*h+t-60) = 0

def factor (r : Nat) := 2^(2-r/4)*3^(3-r%4)

structure Fault where
  u : Nat
  v : Nat
  game : Rank.Star u v
  h : Nat
  large : 5 ≤ h
  patch : Patch u v h
  f : Nat → Nat
  plays : Follows u v (108*h) f
  which : Nat
  small : which ≤ 108
  here : f (108*h+10+5*which) = 0
  before : 0 < which → f (108*h+5+5*which) ≠ 0
  initial : which = 0 → ∀ j, j < v → f (108*h+j) ≠ 0

namespace Fault

variable (x : Fault) {r i d : Nat}

def center (r : Nat) := factor r*x.h
def heap (r i : Nat) := x.center r+i-60
def row (r : Nat) : Nat → Nat := if r = 0 then x.f else value x.u x.v
def start (r : Nat) := if r = 0 then 108*x.h else 0

def env (a : Nat) : Bool :=
  if a = blocked then false
  else if 8001 ≤ a then decide (x.which = a-8001)
  else decide (x.row ((a-1)/640) (x.heap ((a-1)/640) ((a-1)%640)) = 0)

private theorem val_p (hr : r < 11) (hi : i < 640) :
    x.env (p r i) = decide (x.row r (x.heap r i) = 0) := by
  rw [env,ite_eq_right (by unfold p blocked; omega),ite_eq_right (by unfold p; omega),
    show (p r i-1)/640 = r by unfold p; omega, show (p r i-1)%640 = i by unfold p; omega]

private theorem val_tag (hi : i ≤ 108) : x.env (tag i) = decide (x.which = i) := by
  rw [env,ite_eq_right (by unfold tag blocked; omega),ite_eq_left (by unfold tag; omega),
    show tag i-8001 = i by unfold tag; omega]

private theorem top (hi : i < 580) :
    x.env (p 0 (60+i)) = true ↔ x.f (108*x.h+i) = 0 := by
  rw [x.val_p (by decide) (by omega),decide_eq_true_eq,row,ite_eq_left rfl,heap,center,
    show factor 0 = 108 by decide]
  rw [show 108*x.h+(60+i)-60 = 108*x.h+i by omega]

private theorem high (ha : r/4 < 2) (hb : r%4 < 3) : 30 ≤ x.center r := by
  have tab : ∀ k : Fin 12, k.val/4 < 2 → k.val%4 < 3 → 6 ≤ factor k.val := by decide +kernel
  exact Nat.mul_le_mul (tab ⟨r,by omega⟩ ha hb) x.large

private theorem val_gate (ha : r/4 < 2) (hb : r%4 < 3) (hl : 45 ≤ i) (hi : i ≤ 610)
    (hd : d = 2 ∨ d = 3) : x.env (gate r i d) = true ↔ d ∣ x.heap r i ∧
      value x.u x.v (x.heap r i/d) = 0 := by
  let s := if d = 2 then r+4 else r+1
  let t := 60-60/d+i/d
  have hr : 0 < s ∧ s < 11 := by unfold s; split <;> omega
  have ht : t < 640 := by unfold t; rcases hd with rfl|rfl <;> omega
  have H := x.high ha hb
  have hf : factor r = d*factor s := by
    have tab : ∀ k : Fin 12, k.val/4 < 2 → k.val%4 < 3 →
        factor k.val = 2*factor (k.val+4) ∧ factor k.val = 3*factor (k.val+1) := by decide +kernel
    have eq := tab ⟨r,by omega⟩ ha hb
    rcases hd with rfl|rfl
    · exact eq.1
    · exact eq.2
  have eq : x.center r = d*x.center s := by rw [center,hf,Nat.mul_assoc]; rfl
  have dv : d ∣ x.heap r i ↔ i%d = 0 := by
    unfold heap
    rcases hd with rfl|rfl <;> omega
  unfold gate
  rw [dv]
  split
  · rename_i e
    have he : x.heap s t = x.heap r i/d := by
      unfold heap t
      rcases hd with rfl|rfl <;> omega
    change x.env (p s t) = true ↔ _
    rw [x.val_p hr.2 ht,decide_eq_true_eq,row,ite_eq_right (by omega),he,and_iff_right e]
  · rename_i e
    simp [env,e]

private theorem rule (ha : r/4 < 2) (hb : r%4 < 3)
    (b : (r = 0 ∧ 60+x.v ≤ i ∧ i ≤ 610) ∨ (0 < r ∧ 45 ≤ i ∧ i ≤ 360)) :
    x.env (p r i) = !(x.env (p r (i-x.u)) || x.env (p r (i-x.v)) ||
      x.env (gate r i 2) || x.env (gate r i 3)) := by
  have H := x.high ha hb
  have hu := x.game.pos.1
  have hv := x.game.pos.2
  have cap : x.v ≤ 4 := by have h := x.game; unfold Rank.Star at h; omega
  have plays : Follows x.u x.v (x.start r) (x.row r) := by
    by_cases hr : r = 0
    · simpa [start,row,hr] using x.plays
    simpa [start,row,hr] using real_follows hu hv 0
  have enough : x.start r+x.v ≤ x.heap r i := by
    rcases b with ⟨rfl,_,_⟩|⟨_,_,_⟩
    · rw [start,ite_eq_left rfl,heap,center,show factor 0 = 108 by decide]
      omega
    rw [start,ite_eq_right (by omega),heap]
    omega
  have hp : 0 < x.heap r i := by omega
  have gate_iff : 0 ∈ divValues x.u x.v (x.heap r i) ↔
      x.env (gate r i 2) = true ∨ x.env (gate r i 3) = true := by
    rw [x.val_gate ha hb (by omega) (by omega) (Or.inl rfl),
      x.val_gate ha hb (by omega) (by omega) (Or.inr rfl)]
    constructor
    · exact Tracks.gate_cases
    · rintro (⟨he,hz⟩|⟨he,hz⟩)
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,hp,he,rfl⟩,hz⟩
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,hp,he,rfl⟩,hz⟩
  apply Bool.eq_iff_iff.mpr
  rw [x.val_p (by omega) (by omega),x.val_p (by omega) (by omega),x.val_p (by omega) (by omega)]
  simp only [decide_eq_true_eq, Tracks.zero_iff plays enough,
    show x.heap r i-x.u = x.heap r (i-x.u) by unfold heap; omega,
    show x.heap r i-x.v = x.heap r (i-x.v) by unfold heap; omega,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

private theorem selected (i : Nat) (hi : i ≤ 109) (lt : x.which < i) :
    Holds x.env (someTag i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [someTag,holds_union,holds_pos,x.val_tag (by omega),decide_eq_true_eq]
    by_cases e : x.which = i
    · exact .inl e
    exact .inr (ih (by omega) (by omega))

private theorem control_ok (i j : Nat) : Holds x.env (control x.v i j) := by
  unfold control
  split
  · simp [env]
  split
  · exact x.selected _ (by decide) (Nat.lt_succ_of_le x.small)
  split
  · rename_i h
    rw [holds_union,holds_neg,holds_pos,x.val_tag h.2,decide_eq_false_iff_not]
    by_cases e : x.which = i
    · apply Or.inr
      rw [show 70+5*i = 60+(10+5*i) by omega,x.top (by omega),← Nat.add_assoc,← e]
      exact x.here
    exact .inl e
  split
  · rename_i h
    rw [holds_union,holds_neg,holds_neg,x.val_tag h.2.2,decide_eq_false_iff_not]
    by_cases e : x.which = i
    · apply Or.inr
      apply Bool.eq_false_iff.mpr
      unfold Ne
      rw [show 65+5*i = 60+(5+5*i) by omega,x.top (by omega),← Nat.add_assoc,← e]
      exact x.before (by omega)
    exact .inl e
  split
  · rename_i h
    have cap : x.v ≤ 4 := by have g := x.game; unfold Rank.Star at g; omega
    rw [holds_union,holds_neg,holds_neg,x.val_tag (by decide),decide_eq_false_iff_not]
    by_cases e : x.which = 0
    · apply Or.inr
      apply Bool.eq_false_iff.mpr
      unfold Ne
      rw [x.top (by omega)]
      exact x.initial e i h.2
    exact .inl e
  exact holds_top

private theorem part_ok (r i j : Nat) : Holds x.env (part x.u x.v r i j) := by
  unfold part
  split
  · exact x.control_ok _ _
  split
  · split
    · rename_i h
      rw [holds_pos,x.val_p (by decide) (by omega),decide_eq_true_eq,row,
        ite_eq_right (by decide : 4 ≠ 0),heap,center,show factor 4 = 54 by decide]
      exact x.patch i h.1 h.2.1 h.2.2
    exact holds_top
  split
  · rename_i h
    have he := x.rule h.1 h.2.1 h.2.2
    unfold Front.Local.nor
    repeat' split
    all_goals simp only [holds_union,holds_pos,holds_neg,he] <;> grind
  exact holds_top

theorem models (t : Nat) : Holds x.env (input x.u x.v t) := x.part_ok _ _ _

end Fault
end IMark.Long.Train.Pump
