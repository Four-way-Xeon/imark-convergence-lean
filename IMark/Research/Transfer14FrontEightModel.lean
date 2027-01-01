import IMark.Research.Transfer14FrontEightClause
import IMark.Research.Transfer14FrontEightCone
import IMark.Research.Transfer14FrontFiveModel

/-!
# Interpreting the three tests in the true (1,4) game

All three tests use the same environment. At the smallest admitted
scale the active row centres have at least 210 stones, so even the
leftmost subtraction inputs are nonnegative. The centre indices in
the conclusion are in the closed range [−41,57] about their row.
-/

namespace IMark.Long.Train.Eight

open Rank.Transfer.Check Cone

def factor (r : Nat) := 2^(7-r/8)*3^(7-r%8)
def X (h : Nat) := 6^7*h

def Stream (m : Nat) : Prop := ∀ j, j < 8 → value 1 4 (m+5*j) = 0

def Near (h : Nat) : Prop :=
  ∃ r m, r/8 < 7 ∧ r%8 < 7 ∧ factor r*h ≤ m+205 ∧ m ≤ factor r*h+285 ∧
    m%5 = (factor r*h)%5 ∧ Stream m

structure Model where
  h : Nat
  large : 35 ≤ h
  missing : ¬ Near h

namespace Model

variable (x : Model) {r i d k : Nat}

def center (r : Nat) := factor r*x.h
def heap (r i : Nat) := x.center r+i-210

def env (a : Nat) : Bool :=
  if a = blocked then false
  else if a-1 < 536*56 then decide (value 1 4 (x.heap ((a-1)/536) ((a-1)%536)) = 0)
  else decide (value 1 4 (x.heap (56+(a-1-536*56)/276) (100+(a-1-536*56)%276)) = 0)

private theorem val_p (hr : r < 63) (hi : i < 536) (hc : 56 ≤ r → 100 ≤ i ∧ i < 376) :
    x.env (p r i) = decide (value 1 4 (x.heap r i) = 0) := by
  unfold p
  split
  · rw [env,ite_eq_right (by unfold blocked; omega),ite_eq_left (by omega),
      show (1+536*r+i-1)/536 = r by omega,show (1+536*r+i-1)%536 = i by omega]
  · let w := 1+536*56+276*(r-56)+(i-100)
    change x.env w = _
    rw [env,ite_eq_right (by unfold w blocked; omega),ite_eq_right (by unfold w; omega),
      show 56+(w-1-536*56)/276 = r by unfold w; omega,
      show 100+(w-1-536*56)%276 = i by unfold w; omega]

private theorem high (ha : r/8 < 7) (hb : r%8 < 7) : 210 ≤ x.center r := by
  have tab : ∀ k : Fin 64, k.val/8 < 7 → k.val%8 < 7 → 6 ≤ factor k.val := by decide +kernel
  exact Nat.mul_le_mul (tab ⟨r,by omega⟩ ha hb) x.large

private theorem val_gate (ha : r/8 < 7) (hb : r%8 < 7) (hl : 5 ≤ i) (hi : i ≤ 530)
    (hd : d = 2 ∨ d = 3) : x.env (gate r i d) = true ↔ d ∣ x.heap r i ∧
      value 1 4 (x.heap r i/d) = 0 := by
  let s := if d = 2 then r+8 else r+1
  let t := 210-210/d+i/d
  have hr : s < 63 := by unfold s; split <;> omega
  have ht : 100 ≤ t ∧ t < 376 := by unfold t; rcases hd with rfl|rfl <;> omega
  have H := x.high ha hb
  have hf : factor r = d*factor s := by
    have tab : ∀ k : Fin 64, k.val/8 < 7 → k.val%8 < 7 →
        factor k.val = 2*factor (k.val+8) ∧ factor k.val = 3*factor (k.val+1) := by decide +kernel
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
    rw [x.val_p (r := s) (i := t) (by omega) (by omega) (by omega),decide_eq_true_eq,he,and_iff_right e]
  · rename_i e
    simp [env,e]

private theorem rule (ha : r/8 < 7) (hb : r%8 < 7) (hl : 5 ≤ i) (hi : i ≤ 530) :
    x.env (p r i) = !(x.env (p r (i-1)) || x.env (p r (i-4)) ||
      x.env (gate r i 2) || x.env (gate r i 3)) := by
  have H := x.high ha hb
  have hu : 0 < 1 := by decide
  have hv : 1 < 4 := by decide
  have enough : 4 ≤ x.heap r i := by unfold heap; omega
  have hp : 0 < x.heap r i := by omega
  have gate_iff : 0 ∈ divValues 1 4 (x.heap r i) ↔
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
    show x.heap r i-1 = x.heap r (i-1) by unfold heap; omega,
    show x.heap r i-4 = x.heap r (i-4) by unfold heap; omega,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

private theorem no_eight (ha : r/8 < 7) (hb : r%8 < 7) (hl : 5 ≤ i) (hi : i ≤ 495)
    (he : i%5 = 0) :
    x.env (p r i) = false ∨ x.env (p r (i+5)) = false ∨ x.env (p r (i+10)) = false ∨
      x.env (p r (i+15)) = false ∨ x.env (p r (i+20)) = false ∨
      x.env (p r (i+25)) = false ∨ x.env (p r (i+30)) = false ∨ x.env (p r (i+35)) = false := by
  apply Classical.byContradiction
  intro all
  have H := x.high ha hb
  apply x.missing
  refine ⟨r,x.heap r i,ha,hb,?_,?_,?_,?_⟩
  · change x.center r ≤ x.heap r i+205
    unfold heap
    omega
  · change x.heap r i ≤ x.center r+285
    unfold heap
    omega
  · change x.heap r i%5 = x.center r%5
    unfold heap
    omega
  intro j hj
  have h : x.env (p r (i+5*j)) = true := by
    have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at all ⊢ <;> grind
  rw [x.val_p (by omega) (by omega) (by omega),decide_eq_true_eq] at h
  rwa [show x.heap r i+5*j = x.heap r (i+5*j) by unfold heap; omega]

theorem quotient (hr : r < 64) : Q (X x.h) (r/8) (r%8) = x.center r := by
  have tab : ∀ t : Fin 64, 6^7 = 2^(t.val/8)*3^(t.val%8)*factor t.val := by decide +kernel
  have eq : X x.h = 2^(r/8)*(3^(r%8)*(x.center r)) := by
    unfold X center
    rw [tab ⟨r,hr⟩]
    dsimp
    ac_rfl
  rw [Q,eq,Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide)),
    Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

theorem bit (hr : r < 56) (hi : i < 536) :
    x.env (p r i) = true ↔ value 1 4 (Q (X x.h) (r/8) (r%8)+i-210) = 0 := by
  rw [x.val_p (by omega) hi (by omega),decide_eq_true_eq,x.quotient (by omega)]
  rfl

theorem parts {mode : Nat} (rr : ∀ j, Holds x.env (roots mode j))
    (ss : ∀ i j, Holds x.env (signs mode i j)) (r i j : Nat) :
    Holds x.env (part mode r i j) := by
  unfold part
  split
  · exact rr j
  split
  · exact ss i j
  split
  · rename_i h
    obtain ⟨ha,hb,hl,hi⟩ := h
    split
    · have he := x.rule ha hb hl hi
      unfold Front.Local.nor
      repeat' split
      all_goals simp only [holds_union,holds_pos,holds_neg,he] <;> grind
    split
    · rename_i h
      simp only [holds_union,holds_neg,or_assoc]
      exact x.no_eight ha hb hl h.2 h.1
    · exact holds_top
  · exact holds_top

end Model
end IMark.Long.Train.Eight
