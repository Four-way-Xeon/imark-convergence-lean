import IMark.Research.Reverse23Proof
import IMark.Research.Tracks

/-!
# Correctness of the 18-bit reverse decoder

A wrong answer on any positive multiple of 1296 would provide a model of
the clauses checked in Reverse23Proof. For each node, the selected next
wire is exactly the continuation of the executable decision diagram.
-/

namespace IMark.Long.Reverse23.Program

open Rank.Transfer.Check

def outcome (n : Nat) := decide (value 2 3 n = 0)

structure Fault where
  x : Nat
  hx : 0 < x
  bad : decode outcome (1296*x) ≠ outcome (1296*x-1)

namespace Fault

variable (w : Fault) {r t : Nat}

def center (r : Nat) := factor r * w.x
def heap (r t : Nat) := w.center r + t - 60
def bit (r t : Nat) := decide (value 2 3 (w.heap r t) = 0)
def sensors (i : Nat) := outcome (query (1296*w.x) i)

def env (k : Nat) : Bool :=
  if k < 5000 then
    if k ≤ 1 then false else w.bit ((k-2)/128) ((k-2)%128)
  else run w.sensors 16 (k-5000)

private theorem read_atom (r : Nat) (ht : t < 128) (hr : r < 36 := by omega) : w.env (atom r t) = w.bit r t := by
  rw [env,atom,ite_eq_left (by omega),ite_eq_right (by omega)]
  congr 1 <;> omega

private theorem halves (hr : r < 36) (hi : 0 < r/6%6) :
    w.center r = 2*w.center (r-6) := by
  have tab : ∀ r : Fin 36, 0 < r.val/6%6 → factor r.val = 2*factor (r.val-6) :=
    by decide +kernel
  rw [center,center,tab ⟨r,hr⟩ hi,Nat.mul_assoc]

private theorem thirds (hr : r < 36) (hj : 0 < r%6) :
    w.center r = 3*w.center (r-1) := by
  have tab : ∀ r : Fin 36, 0 < r.val%6 → factor r.val = 3*factor (r.val-1) :=
    by decide +kernel
  rw [center,center,tab ⟨r,hr⟩ hj,Nat.mul_assoc]

private theorem half_ok (hr : r < 36) (hi : 0 < r/6%6) (ht : t ≤ 120)
    (large : 63 ≤ w.center r + t) :
    w.env (half r t) = true ↔ 2 ∣ w.heap r t ∧ value 2 3 (w.heap r t / 2) = 0 := by
  have recs := w.halves hr hi
  rw [half]
  split
  · rw [w.read_atom _ (by omega), bit, decide_eq_true_eq,
      show w.heap (r-6) (30+t/2) = w.heap r t/2 by unfold heap; omega]
    exact iff_and_self.mpr fun _ => by unfold heap; omega
  have bad : ¬2 ∣ w.heap r t := by unfold heap; omega
  simp [env,bad]

private theorem third_ok (hr : r < 36) (hj : 0 < r%6) (ht : t ≤ 120)
    (large : 63 ≤ w.center r + t) :
    w.env (third r t) = true ↔ 3 ∣ w.heap r t ∧ value 2 3 (w.heap r t / 3) = 0 := by
  have recs := w.thirds hr hj
  rw [third]
  split
  · rw [w.read_atom _ (by omega), bit, decide_eq_true_eq,
      show w.heap (r-1) (40+t/3) = w.heap r t/3 by unfold heap; omega]
    exact iff_and_self.mpr fun _ => by unfold heap; omega
  have bad : ¬3 ∣ w.heap r t := by unfold heap; omega
  simp [env,bad]

private theorem apply_nor {z a b c d : Nat} (j : Nat)
    (eq : w.env z = !(w.env a || w.env b || w.env c || w.env d)) :
    Holds w.env (nor z a b c d j) := by
  unfold nor
  repeat' first | split
  all_goals simp only [holds_union,holds_pos,holds_neg,eq] <;> grind

private theorem row_ok (hr : r < 36) (t j : Nat) : Holds w.env (row r t j) := by
  rw [row]
  split
  · exact holds_top
  have base := w.hx
  have high : factor r ≤ w.center r := Nat.le_mul_of_pos_right _ base
  have large : 63 ≤ w.center r+t := by omega
  have ok : 3 ≤ w.heap r t := by unfold heap; omega
  have gate : 0 ∈ divValues 2 3 (w.heap r t) ↔
      w.env (half r t) = true ∨ w.env (third r t) = true := by
    rw [w.half_ok hr (by omega) (by omega) large,w.third_ok hr (by omega) (by omega) large]
    constructor
    · exact Tracks.gate_cases
    rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩
  apply w.apply_nor
  rw [w.read_atom _ (by omega),w.read_atom _ (by omega),w.read_atom _ (by omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [bit,decide_eq_true_eq,Tracks.real_zero_iff (u := 2) (by decide) (by decide) ok,
    show w.heap r t-2 = w.heap r (t-2) by unfold heap; omega,
    show w.heap r t-3 = w.heap r (t-3) by unfold heap; omega,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

private theorem wire_ok (i : Nat) : w.env (wire i) = run w.sensors 16 i := by
  simp [env,wire,show ¬ 5000+i < 5000 by omega]

private theorem signal_ok {i : Nat} (hi : i < 18) : w.env (signal i) = w.sensors i := by
  have tab : ∀ j : Fin 18, triple.getD j.val 0 < 128 ∧ twice.getD (j.val-6) 0 < 128 :=
    by decide +kernel
  obtain ⟨ht,hu⟩ := tab ⟨i,hi⟩
  rw [signal,sensors,query]
  split
  · rw [w.read_atom _ ht]
    simp [bit,heap,center,factor,outcome,← Nat.mul_assoc]
  rw [w.read_atom _ hu]
  simp [bit,heap,center,factor,outcome,← Nat.mul_assoc]

private theorem branch_ok (i j : Nat) : Holds w.env (branch i j) := by
  rw [branch]
  split
  · exact holds_top
  have hi : i < 47 := by omega
  have e := (table i hi).2 (by omega)
  have same := advance (read := w.sensors) (by omega) hi
  dsimp only
  split
  · simp only [holds_union,holds_neg,holds_pos,w.wire_ok,w.signal_ok e.1]
    grind
  split
  · simp only [holds_union,holds_neg,holds_pos,w.wire_ok,w.signal_ok e.1]
    grind
  split <;> simp only [holds_union,holds_neg,holds_pos,w.wire_ok,w.signal_ok e.1] <;> grind

private theorem goal_ok (j : Nat) : Holds w.env (goal j) := by
  have bad : run w.sensors 16 46 ≠ w.bit 28 59 := by
    have h := w.bad
    change run w.sensors 16 46 ≠ outcome (1296*w.x-1) at h
    simpa [bit,heap,center,factor,outcome] using h
  rw [goal]
  split
  · simp [env]
  split
  · rw [holds_neg,w.wire_ok]; rfl
  split
  · rw [holds_pos,w.wire_ok]; rfl
  split <;> simp only [holds_union,holds_neg,holds_pos,w.wire_ok,
    w.read_atom 28 (by decide : 59 < 128)] <;> grind

theorem satisfies (n : Nat) : Holds w.env (input n) := by
  rw [input]
  dsimp only
  split
  · exact w.row_ok (by assumption) _ _
  split
  · exact w.branch_ok _ _
  exact w.goal_ok _

end Fault

/-- Direct computation using only 18 candidate observations strictly
above the anchor. The decision diagram reads at most 16 of them. -/
theorem decode_correct {x : Nat} (hx : 0 < x) (hd : 1296 ∣ x) :
    decode outcome x = outcome (x-1) := by
  obtain ⟨a,rfl⟩ := hd
  apply Classical.byContradiction
  intro bad
  let w : Fault := ⟨a,Nat.pos_of_mul_pos_left hx,bad⟩
  exact impossible w.satisfies

/-- Values outside these 18 positions may be filled arbitrarily. -/
theorem decode_of_samples {x : Nat} {f : Nat → Bool} (hx : 0 < x) (hd : 1296 ∣ x)
    (samples : ∀ j < 18, f (query x j) = outcome (query x j)) :
    decode f x = outcome (x-1) :=
  (decode_congr samples).trans (decode_correct hx hd)

/-- No hypothesis about the true values at smaller heaps is needed. -/
theorem recover {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (dx : 1296 ∣ x) (dy : 1296 ∣ y)
    (h : ∀ j < 18, outcome (query x j) = outcome (query y j)) :
    outcome (x-1) = outcome (y-1) :=
  (decode_correct hx dx).symm.trans ((decode_congr h).trans (decode_correct hy dy))

/-- Even a single changed outcome forces a change in at least one
of the corresponding higher observations. -/
theorem distinguish {x y : Nat} (hx : 0 < x) (hy : 0 < y)
    (dx : 1296 ∣ x) (dy : 1296 ∣ y) (ne : outcome (x-1) ≠ outcome (y-1)) :
    ∃ j < 18, outcome (query x j) ≠ outcome (query y j) := by
  apply Classical.byContradiction
  intro no
  exact ne (recover hx hy dx dy (fun j hj =>
    Classical.byContradiction fun off => no ⟨j,hj,off⟩))

end IMark.Long.Reverse23.Program
