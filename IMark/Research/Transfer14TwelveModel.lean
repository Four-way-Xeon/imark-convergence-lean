import IMark.Research.Transfer14TwelveClause
import IMark.Research.Tracks

/-!
# Interpreting a twelve-step certificate on the actual game

A proposed failure supplies the only non-game data: the tag of the
failed condition and the centre multiplier h. All other active atoms
are evaluated directly on the Grundy sequence.
-/

namespace IMark.Long.Train.Twelve

open Rank.Transfer.Check Tracks

/-- No zero at any twelfth heap in the indicated interval of indices. -/
def Dry (A B : Nat) : Prop :=
  ∀ i, A ≤ i → i ≤ B → value 2 3 (12*i) ≠ 0

def Hit (h base q n : Nat) : Prop :=
  ∃ k, k < n ∧ flank 1 (base+k) q ∧ value 2 3 (18*h+(base+k)-504) = 0

structure Fault where
  h : Nat
  large : 10 ≤ h
  dry : Dry (18*h-40) (18*h+40)
  which : Nat
  small : which < 6
  bad : if which = 0 then ∀ q, q < 5 → Hit h 486 q 18
    else ¬ Hit h 486 (which-1) 18 ∧ Hit h 504 (which-1) 18

namespace Fault

variable (x : Fault) {r i d : Nat}

def center (r : Nat) := factor r*x.h
def heap (r i : Nat) := x.center r+i-504

def env (a : Nat) : Bool :=
  if a = blocked then false
  else if 16001 ≤ a then decide (x.which = a-16001)
  else decide (value 2 3 (x.heap ((a-1)/1024) ((a-1)%1024)) = 0)

private theorem val_p (hr : r < 15) (hi : i < 1024) :
    x.env (p r i) = decide (value 2 3 (x.heap r i) = 0) := by
  rw [env,ite_eq_right (by unfold p blocked; omega),ite_eq_right (by unfold p; omega),
    show (p r i-1)/1024 = r by unfold p; omega, show (p r i-1)%1024 = i by unfold p; omega]

private theorem val_tag (hi : i < 6) : x.env (tag i) = decide (x.which = i) := by
  rw [env,ite_eq_right (by unfold tag blocked; omega),ite_eq_left (by unfold tag; omega),
    show tag i-16001 = i by unfold tag; omega]

private theorem high (h : 507 ≤ factor r*10+i) : 507 ≤ x.center r+i :=
  Nat.le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left _ x.large) _)

private theorem val_gate (ha : r/4 < 3) (hb : r%4 < 3) (hi : i ≤ 990)
    (hc : 507 ≤ factor r*10+i) (hd : d = 2 ∨ d = 3) :
    x.env (gate r i d) = true ↔ d ∣ x.heap r i ∧ value 2 3 (x.heap r i/d) = 0 := by
  let s := if d = 2 then r+4 else r+1
  let t := 504-504/d+i/d
  have hr : s < 15 := by unfold s; split <;> omega
  have ht : t < 1024 := by unfold t; rcases hd with rfl|rfl <;> omega
  have H := x.high hc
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
    rw [x.val_p hr ht,decide_eq_true_eq,he,and_iff_right e]
  · rename_i e
    simp [env,e]

private theorem rule (ha : r/4 < 3) (hb : r%4 < 3) (hl : 18 ≤ i) (hi : i ≤ 990)
    (hc : 507 ≤ factor r*10+i) :
    x.env (p r i) = !(x.env (p r (i-2)) || x.env (p r (i-3)) ||
      x.env (gate r i 2) || x.env (gate r i 3)) := by
  have H := x.high hc
  have enough : 3 ≤ x.heap r i := by unfold heap; omega
  have hp : 0 < x.heap r i := by omega
  have gate_iff : 0 ∈ divValues 2 3 (x.heap r i) ↔
      x.env (gate r i 2) = true ∨ x.env (gate r i 3) = true := by
    rw [x.val_gate ha hb hi hc (Or.inl rfl),x.val_gate ha hb hi hc (Or.inr rfl)]
    constructor
    · exact Tracks.gate_cases
    · rintro (⟨he,hz⟩|⟨he,hz⟩)
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,hp,he,rfl⟩,hz⟩
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,hp,he,rfl⟩,hz⟩
  apply Bool.eq_iff_iff.mpr
  rw [x.val_p (by omega) (by omega),x.val_p (by omega) (by omega),x.val_p (by omega) (by omega)]
  simp only [decide_eq_true_eq, Tracks.real_zero_iff (u := 2) (by decide) (by decide) enough,
    show x.heap r i-2 = x.heap r (i-2) by unfold heap; omega,
    show x.heap r i-3 = x.heap r (i-3) by unfold heap; omega,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

private theorem selected (i : Nat) (hi : i ≤ 6) (lt : x.which < i) :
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
    have := x.large
    have e : x.heap 0 i = 12*(18*x.h+i/12-42) := by
      change 216*x.h+i-504 = _
      omega
    have hp := x.val_p (r := 0) (i := i) (by decide) (by omega)
    rw [holds_neg,hp,decide_eq_false_iff_not,e]
    exact x.dry (18*x.h+i/12-42) (by omega) (by omega)
  exact holds_top

private theorem hit {base q n : Nat} (h : Hit x.h base q n) (hi : base+n ≤ 522) :
    Holds x.env (hitClause base q n) := by
  induction n with
  | zero => obtain ⟨k,hk,_⟩ := h; omega
  | succ n ih =>
    obtain ⟨k,hk,pair,z⟩ := h
    rw [hitClause]
    by_cases e : k = n
    · subst k
      unfold flank at pair
      have hp := x.val_p (r := 9) (i := base+n) (by decide) (by omega)
      rw [ite_eq_left pair,holds_union,holds_pos,hp,decide_eq_true_eq]
      left
      exact z
    have old := ih ⟨k,by omega,pair,z⟩ (by omega)
    split
    · exact holds_union.mpr (.inr old)
    exact old

private theorem slots_ok (q j : Nat) : Holds x.env (slots q j) := by
  unfold slots
  split
  · rename_i hq
    have bad := x.bad
    split
    · rw [holds_union,holds_neg,x.val_tag (by decide),decide_eq_false_iff_not]
      by_cases e : x.which = 0
      · rw [ite_eq_left e] at bad
        exact .inr (x.hit (bad q hq) (by decide))
      exact .inl e
    by_cases e : x.which = q+1
    · rw [ite_eq_right (by omega),show x.which-1 = q by omega] at bad
      split
      · exact holds_union.mpr (.inr (x.hit bad.2 (by decide)))
      split
      · rename_i cond
        have hp := x.val_p (r := 9) (i := 486+(j-2)) (by decide) (by omega)
        rw [holds_union,holds_neg,holds_neg,hp,decide_eq_false_iff_not]
        exact .inr fun z => bad.1 ⟨j-2,by omega,cond.2,z⟩
      exact holds_top
    have ok : Holds x.env (neg (tag (q+1))) := by
      rw [holds_neg,x.val_tag (by omega),decide_eq_false_iff_not]
      exact e
    split
    · exact holds_union.mpr (.inl ok)
    split
    · exact holds_union.mpr (.inl ok)
    exact holds_top
  exact holds_top

private theorem part_ok (r i j : Nat) : Holds x.env (part r i j) := by
  unfold part
  split
  · exact x.select_ok _ _
  split
  · exact x.slots_ok _ _
  split
  · rename_i h
    split
    · rename_i hb
      have he := x.rule h.1 hb h.2.1 h.2.2.1 h.2.2.2
      unfold Front.Local.nor
      repeat' split
      all_goals simp only [holds_union,holds_pos,holds_neg,he] <;> grind
    have H := x.high h.2.2.2
    have enough : 3 ≤ x.heap r i := by unfold heap; omega
    rw [holds_union,holds_neg,holds_neg,x.val_p (by omega) (by omega),
      x.val_p (by omega) (by omega),decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases z : value 2 3 (x.heap r i) = 0
    · right
      split
      · rw [show x.heap r (i-2) = x.heap r i-2 by unfold heap; omega]
        exact sub_u_ne (by decide) (by omega) z
      rw [show x.heap r (i-3) = x.heap r i-3 by unfold heap; omega]
      exact sub_v_ne (by decide) enough z
    exact .inl z
  exact holds_top

theorem models (t : Nat) : Holds x.env (input t) := x.part_ok _ _ _

end Fault
end IMark.Long.Train.Twelve
