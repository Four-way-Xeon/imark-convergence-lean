import IMark.Research.Transfer14BandRowClause
import IMark.Research.RankCuts

/-!
# The one-row strip implies local exclusion

The environment gives the true value of every tested zero bit.
The selected index must satisfy at least one of three conditions:
the heap is zero, or an exact quotient by two or three is zero.
The two resolution books exclude all three.
-/

namespace IMark.Long.Train.SingleRow

open Rank.Transfer.Check

def Tile (u v n : Nat) : Prop :=
  if u = 1 then value u v (n+14) = 0 ∧
    (value u v (n+6) = 0 ∨ value u v (n+11) = 0 ∨ value u v (n+21) = 0)
  else value u v (n+2) = 0 ∧ value u v (n+3) = 0 ∧
    (value u v (n+12) = 0 ∨ value u v (n+17) = 0 ∨ value u v (n+22) = 0)

def Strip (u v A L : Nat) : Prop :=
  ∀ j, j < L → Tile u v (A+30*j)

def factor (r : Nat) := 2^(3-r/4)*3^(3-r%4)

structure Fault where
  u : Nat
  v : Nat
  game : Rank.Star u v
  h : Nat
  large : 12 ≤ h
  tile : Strip u v (216*h-60) 40
  which : Nat
  small : which < 216
  bad : value u v (216*h+5*which) = 0 ∨ 0 ∈ divValues u v (216*h+5*which)

namespace Fault

variable (x : Fault) {r i d : Nat}

def center (r : Nat) := factor r*x.h
def heap (r i : Nat) := x.center r+i-90

def env (a : Nat) : Bool :=
  if a = blocked then false
  else if 19001 ≤ a then decide (x.which = a-19001)
  else decide (value x.u x.v (x.heap ((a-1)/1280) ((a-1)%1280)) = 0)

private theorem val_p (hr : r < 15) (hi : i < 1280) (safe : 11 ≤ r → i < 700) :
    x.env (p r i) = decide (value x.u x.v (x.heap r i) = 0) := by
  rw [env,ite_eq_right (by unfold p blocked; omega),ite_eq_right (by unfold p; omega),
    show (p r i-1)/1280 = r by unfold p; omega, show (p r i-1)%1280 = i by unfold p; omega]

private theorem val_tag (hi : i < 216) : x.env (tag i) = decide (x.which = i) := by
  rw [env,ite_eq_right (by unfold tag blocked; omega),ite_eq_left (by unfold tag; omega),
    show tag i-19001 = i by unfold tag; omega]

private theorem high (ha : r/4 < 3) (hb : r%4 < 3) : 72 ≤ x.center r := by
  have tab : ∀ k : Fin 16, k.val/4 < 3 → k.val%4 < 3 → 6 ≤ factor k.val := by decide +kernel
  exact Nat.mul_le_mul (tab ⟨r,by omega⟩ ha hb) x.large

private theorem val_gate (ha : r/4 < 3) (hb : r%4 < 3) (hl : 30 ≤ i) (hi : i ≤ 1230)
    (hd : d = 2 ∨ d = 3) : x.env (gate r i d) = true ↔ d ∣ x.heap r i ∧
      value x.u x.v (x.heap r i/d) = 0 := by
  let s := if d = 2 then r+4 else r+1
  let t := 90-90/d+i/d
  have hr : s < 15 := by unfold s; split <;> omega
  have ht : t < 700 := by unfold t; rcases hd with rfl|rfl <;> omega
  have H := x.high ha hb
  have hf : factor r = d*factor s := by
    have tab : ∀ k : Fin 16, k.val/4 < 3 → k.val%4 < 3 →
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
    rw [x.val_p hr (i := t) (by omega) (by omega),decide_eq_true_eq,he,and_iff_right e]
  · rename_i e
    simp [env,e]

private theorem rule (ha : r/4 < 3) (hb : r%4 < 3) (hl : 30 ≤ i) (hi : i ≤ 1230) :
    x.env (p r i) = !(x.env (p r (i-x.u)) || x.env (p r (i-x.v)) ||
      x.env (gate r i 2) || x.env (gate r i 3)) := by
  have H := x.high ha hb
  have hu := x.game.pos.1
  have hv := x.game.pos.2
  have cap : x.v ≤ 4 := by have h := x.game; unfold Rank.Star at h; omega
  have enough : x.v ≤ x.heap r i := by unfold heap; omega
  have hp : 0 < x.heap r i := by omega
  have gate_iff : 0 ∈ divValues x.u x.v (x.heap r i) ↔
      x.env (gate r i 2) = true ∨ x.env (gate r i 3) = true := by
    rw [x.val_gate ha hb hl hi (Or.inl rfl),x.val_gate ha hb hl hi (Or.inr rfl)]
    constructor
    · exact Tracks.gate_cases
    · rintro (⟨he,hz⟩|⟨he,hz⟩)
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,hp,he,rfl⟩,hz⟩
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,hp,he,rfl⟩,hz⟩
  apply Bool.eq_iff_iff.mpr
  rw [x.val_p (by omega) (by omega) (by omega),x.val_p (by omega) (by omega) (by omega),x.val_p (by omega) (by omega) (by omega)]
  simp only [decide_eq_true_eq, Tracks.real_zero_iff hu hv enough,
    show x.heap r i-x.u = x.heap r (i-x.u) by unfold heap; omega,
    show x.heap r i-x.v = x.heap r (i-x.v) by unfold heap; omega,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

private theorem selected (i : Nat) (hi : i ≤ 216) (lt : x.which < i) :
    Holds x.env (someTag i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [someTag,holds_union,holds_pos,x.val_tag (by omega),decide_eq_true_eq]
    by_cases e : x.which = i
    · exact .inl e
    exact .inr (ih (by omega) (by omega))

private theorem select_ok (i j : Nat) : Holds x.env (select i j) := by
  unfold select
  split
  · simp [env]
  split
  · exact x.selected _ (by decide) x.small
  split
  · rename_i hi
    dsimp only
    simp only [holds_union,holds_neg,holds_pos,x.val_tag hi,decide_eq_false_iff_not]
    by_cases e : x.which = i
    · rw [x.val_gate (by decide) (by decide) (by omega) (by omega) (Or.inl rfl),
        x.val_gate (by decide) (by decide) (by omega) (by omega) (Or.inr rfl),
        x.val_p (by decide) (by omega) (by omega),decide_eq_true_eq,← e]
      have eq : x.heap 0 (90+5*x.which) = 216*x.h+5*x.which := by
        rw [heap,center,show factor 0 = 216 by decide]
        omega
      rw [eq]
      rcases x.bad with z|g
      · exact .inl (.inl (.inr z))
      rcases Tracks.gate_cases g with h|h
      · exact .inl (.inr h)
      exact .inr h
    exact .inl (.inl (.inl e))
  exact holds_top

private theorem top (hi : i < 40) (hd : d ≤ 22) :
    x.env (p 0 (30+30*i+d)) = true ↔ value x.u x.v (216*x.h-60+30*i+d) = 0 := by
  have := x.large
  rw [x.val_p (by decide) (by omega) (by omega),decide_eq_true_eq,heap,center,show factor 0 = 216 by decide,
    show 216*x.h+(30+30*i+d)-90 = 216*x.h-60+30*i+d by omega]

private theorem slots_ok (i j : Nat) : Holds x.env (slots x.u i j) := by
  unfold slots
  split
  · rename_i hi
    have h := x.tile i hi
    unfold Tile at h
    dsimp only
    split
    · rename_i e
      rw [ite_eq_left e] at h
      split
      · rw [holds_pos,x.top hi (by decide)]
        exact h.1
      rw [holds_union,holds_union,holds_pos,holds_pos,holds_pos,
        x.top hi (by decide),x.top hi (by decide),x.top hi (by decide),or_assoc]
      exact h.2
    · rename_i e
      rw [ite_eq_right e] at h
      split
      · rw [holds_pos,x.top hi (by decide)]
        exact h.1
      split
      · rw [holds_pos,x.top hi (by decide)]
        exact h.2.1
      rw [holds_union,holds_union,holds_pos,holds_pos,holds_pos,
        x.top hi (by decide),x.top hi (by decide),x.top hi (by decide),or_assoc]
      exact h.2.2
  exact holds_top

private theorem part_ok (r i j : Nat) : Holds x.env (part x.u x.v r i j) := by
  unfold part
  split
  · exact x.select_ok _ _
  split
  · exact x.slots_ok _ _
  split
  · rename_i h
    have he := x.rule h.1 h.2.1 h.2.2.1 h.2.2.2
    unfold Front.Local.nor
    repeat' split
    all_goals simp only [holds_union,holds_pos,holds_neg,he] <;> grind
  exact holds_top

theorem models (t : Nat) : Holds x.env (input x.u x.v t) := x.part_ok _ _ _

end Fault
end IMark.Long.Train.SingleRow
