import IMark.Research.Transfer14FrontFiveClause

/-!
# Interpreting the aligned rows

At an active row the block index is a multiple of six. At the first
possible input column the heap is at least fifteen, even for h=3.
Divisibility of a heap is determined by the column alone. An
unavailable division is represented by a fixed false atom.
-/

namespace IMark.Long.Train

def Run (u v m k : Nat) : Prop := ∀ j, j < k → value u v (5*(m+j)) = 0

namespace Aligned

open Rank.Transfer.Check

def factor (r : Nat) := 2^(6-r/7)*3^(6-r%7)

def Near (u v h : Nat) : Prop :=
  ∃ r m, r/7 < 6 ∧ r%7 < 6 ∧ factor r*h ≤ m+15 ∧ m ≤ factor r*h+11 ∧ Run u v m 5

structure Model where
  u : Nat
  v : Nat
  h : Nat
  hu : 0 < u
  hv : u < v
  bound : v ≤ 4
  large : 3 ≤ h
  root : value u v (5*(46656*h)) = 0
  missing : ¬ Near u v h

namespace Model

variable (x : Model) {r i d k : Nat}

def center (r : Nat) := factor r*x.h
def heap (r i : Nat) := 5*x.center r+i-240

def env (a : Nat) : Bool :=
  if a = blocked then false
  else decide (value x.u x.v (x.heap ((a-1)/512) ((a-1)%512)) = 0)

private theorem val_p (hr : r < 49) (hi : i < 512) :
    x.env (p r i) = decide (value x.u x.v (x.heap r i) = 0) := by
  rw [env,ite_eq_right (by unfold p blocked; omega),
    show (p r i-1)/512 = r by unfold p; omega,
    show (p r i-1)%512 = i by unfold p; omega]

private theorem high (ha : r/7 < 6) (hb : r%7 < 6) : 18 ≤ x.center r := by
  have tab : ∀ k : Fin 49, k.val/7 < 6 → k.val%7 < 6 → 6 ≤ factor k.val := by decide +kernel
  exact Nat.mul_le_mul (tab ⟨r,by omega⟩ ha hb) x.large

private theorem val_gate (ha : r/7 < 6) (hb : r%7 < 6) (hl : 165 ≤ i) (hi : i ≤ 315)
    (hd : d = 2 ∨ d = 3) : x.env (gate r i d) = true ↔ d ∣ x.heap r i ∧
      value x.u x.v (x.heap r i/d) = 0 := by
  let s := if d = 2 then r+7 else r+1
  let t := 240-240/d+i/d
  have hr : s < 49 := by unfold s; split <;> omega
  have ht : t < 512 := by unfold t; rcases hd with rfl|rfl <;> omega
  have H := x.high ha hb
  have hf : factor r = d*factor s := by
    have tab : ∀ k : Fin 49, k.val/7 < 6 → k.val%7 < 6 →
        factor k.val = 2*factor (k.val+7) ∧ factor k.val = 3*factor (k.val+1) := by decide +kernel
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

private theorem rule (ha : r/7 < 6) (hb : r%7 < 6) (hl : 165 ≤ i) (hi : i ≤ 315) :
    x.env (p r i) = !(x.env (p r (i-x.u)) || x.env (p r (i-x.v)) ||
      x.env (gate r i 2) || x.env (gate r i 3)) := by
  have H := x.high ha hb
  have hu := x.hu
  have hv := x.hv
  have cap := x.bound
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
  rw [x.val_p (by omega) (by omega),x.val_p (by omega) (by omega),x.val_p (by omega) (by omega)]
  simp only [decide_eq_true_eq, Tracks.real_zero_iff hu hv enough,
    show x.heap r i-x.u = x.heap r (i-x.u) by unfold heap; omega,
    show x.heap r i-x.v = x.heap r (i-x.v) by unfold heap; omega,
    Bool.not_eq_true',Bool.or_eq_false_iff]
  grind

private theorem no_five (ha : r/7 < 6) (hb : r%7 < 6) (hl : 165 ≤ i) (hi : i ≤ 295)
    (he : i%5 = 0) :
    x.env (p r i) = false ∨ x.env (p r (i+5)) = false ∨ x.env (p r (i+10)) = false ∨
      x.env (p r (i+15)) = false ∨ x.env (p r (i+20)) = false := by
  apply Classical.byContradiction
  intro all
  have H := x.high ha hb
  apply x.missing
  let m := x.center r + i/5 - 48
  refine ⟨r,m,ha,hb,?_,?_,?_⟩
  · change x.center r ≤ m+15
    unfold m
    omega
  · change m ≤ x.center r+11
    unfold m
    omega
  intro j hj
  have h : x.env (p r (i+5*j)) = true := by
    have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases c with rfl|rfl|rfl|rfl|rfl <;> simp at all ⊢ <;> grind
  rw [x.val_p (by omega) (by omega),decide_eq_true_eq] at h
  rwa [show 5*(m+j) = x.heap r (i+5*j) by unfold heap m; omega]

private theorem origin : x.heap 0 240 = 5*(46656*x.h) := by
  exact Nat.add_sub_cancel (5*(46656*x.h)) 240

private theorem part_ok (r i j : Nat) : Holds x.env (part x.u x.v r i j) := by
  unfold part
  split
  · split
    · apply holds_pos.mpr
      exact (x.val_p (by decide : 0 < 49) (by decide : 240 < 512)).trans
        (decide_eq_true (x.origin.symm ▸ x.root))
    · simp [env]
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
      exact x.no_five ha hb hl h.2 h.1
    · exact holds_top
  · exact holds_top

theorem models (k : Nat) : Holds x.env (input x.u x.v k) := x.part_ok _ _ _

end Model
end Aligned
end IMark.Long.Train
