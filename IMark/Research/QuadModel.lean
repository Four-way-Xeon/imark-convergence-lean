import IMark.Research.QuadClause
import IMark.Research.TwinSixModel

/-!
# Interpreting the four equal windows

Only the outcome words in the four top rows agree. Each division
reads the actual outcome in its own row of floor quotients. A set
flag means there is a discrepancy somewhere in the first 36
positions from the centre when compared to a shift by thirty.
-/

namespace IMark.Long.Quad

open Rank.Transfer.Check
open TwinSix (atom clk residue rule point)

structure Board (u v : Nat) where
  x : Nat → Nat
  hu : 0 < u
  hv : u < v
  h5 : u+v = 5
  large : ∀ s, s < 4 → 33264 ≤ x s
  alignment : ∀ s, s < 4 → x s % 36 = 6*s
  same : ∀ s, s < 4 → ∀ i, i ≤ 304 →
    (value u v (x 0+i-154) = 0 ↔ value u v (x s+i-154) = 0)
  fail : ∃ i, i < 36 ∧ ¬ (value u v (x 0+i) = 0 ↔ value u v (x 0+i+30) = 0)

namespace Board

variable {u v : Nat} (w : Board u v) {r t i d : Nat}

def factor (r : Nat) := 2^(r/5%5)*3^(r%5)
def center (r : Nat) := w.x (r/25) / factor r
def heap (r t : Nat) := w.center r + t - 154
def bit (r t : Nat) := point u v (w.heap r t)

def cell (r t : Nat) : Bool :=
  if r = 100 then point u v (w.x 0+t) != point u v (w.x 0+t+30)
  else if t < 310 then w.bit r t
  else if t < 312 then decide (w.center r%2 = t-310)
  else decide (w.center r%3 = t-312)

def env (n : Nat) := w.cell ((n-1)/320) ((n-1)%320)

private theorem atom_ok (r : Nat) (ht : t < 320) :
    w.env (atom r t) = w.cell r t := by
  unfold env atom
  congr 1 <;> omega

private theorem eq_root (r : Nat) (h : r%25 = 0) : w.center r = w.x (r/25) := by
  simp [center,factor,show r/5%5 = 0 by omega,show r%5 = 0 by omega]

private theorem at_six (s : Nat) : w.center (25*s+6) = w.x s / 6 := by
  unfold center factor
  rw [show (25*s+6)/25 = s by omega,show (25*s+6)/5%5 = 1 by omega,
    show (25*s+6)%5 = 1 by omega]

private theorem root_bit (t : Nat) : w.bit 0 t = point u v (w.x 0+t-154) := by
  unfold bit heap
  exact congrArg (fun n => point u v (n+t-154)) (w.eq_root 0 (by decide))

private theorem zero_ok (hr : r < 100) (ht : t ≤ 304) :
    w.env (zero r t) = w.bit r t := by
  unfold zero
  rw [w.atom_ok _ (by omega),cell,ite_eq_right (by split <;> omega),ite_eq_left (by omega)]
  by_cases h : r%25 = 0
  · rw [ite_eq_left h,w.root_bit]
    unfold bit heap
    rw [w.eq_root _ h]
    exact decide_eq_decide.mpr (w.same (r/25) (by omega) t ht)
  rw [ite_eq_right h]

private theorem clk_ok (hr : r < 100) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    w.env (clk r d t) = decide (w.center r%d = t) := by
  unfold clk
  rw [w.atom_ok _ (by split <;> omega),cell,ite_eq_right (by omega)]
  rcases hd with rfl | rfl
  · simp only [↓reduceIte,ite_eq_right (by omega : ¬310+t < 310),
      ite_eq_left (by omega : 310+t < 312),Nat.add_sub_cancel_left]
  · simp only [ite_eq_right (by decide : ¬3 = 2),ite_eq_right (by omega : ¬312+t < 310),
      ite_eq_right (by omega : ¬312+t < 312),Nat.add_sub_cancel_left]

private theorem high (r : Nat) (hr : r < 100) (ha : r%25 < 20) (hb : r%5 < 4) :
    154 ≤ w.center r := by
  have bound : 0 < factor r ∧ factor r ≤ 216 := by
    unfold factor
    exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r/5%5 ≤ 3))
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : r%5 ≤ 3))⟩
  apply (Nat.le_div_iff_mul_le bound.1).mpr
  have := w.large (r/25) (by omega)
  omega

private theorem half_eq (hr : r < 100) (ok : r%25 < 20) :
    w.center (r+5) = w.center r / 2 := by
  have fact : ∀ a : Fin 100, a.val%25 < 20 → factor (a.val+5) = factor a.val*2 :=
    by decide +kernel
  rw [center,center,fact ⟨r,hr⟩ ok,Nat.div_div_eq_div_mul,show (r+5)/25=r/25 by omega]

private theorem third_eq (hr : r < 100) (ok : r%5 < 4) :
    w.center (r+1) = w.center r / 3 := by
  have fact : ∀ a : Fin 100, a.val%5 < 4 → factor (a.val+1) = factor a.val*3 :=
    by decide +kernel
  rw [center,center,fact ⟨r,hr⟩ ok,Nat.div_div_eq_div_mul,show (r+1)/25=r/25 by omega]

private theorem clock_ok (r j : Nat) : Holds w.env (clock r j) := by
  unfold clock
  split
  · exact holds_top
  rename_i low
  have h₂ (i : Nat) (hi : i < 2) :
      w.env (clk r 2 i) = decide (w.center r%2 = i) := w.clk_ok (by omega) (.inl rfl) hi
  have h₃ (i : Nat) (hi : i < 3) :
      w.env (clk r 3 i) = decide (w.center r%3 = i) := w.clk_ok (by omega) (.inr rfl) hi
  split
  · simp [h₂ 0 (by decide),h₂ 1 (by decide)]
    omega
  split
  · simp [h₃ 0 (by decide),h₃ 1 (by decide),h₃ 2 (by decide)]
    omega
  split
  · simp [h₂ 1 (by decide),h₂ 0 (by decide)]
    omega
  split
  · simp [h₃ 1 (by decide),h₃ 0 (by decide)]
    omega
  split
  · simp [h₃ 2 (by decide),h₃ 0 (by decide)]
    omega
  split
  · simp [h₃ 2 (by decide),h₃ 1 (by decide)]
    omega
  split
  · rename_i cond
    dsimp only
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_pos,
      h₂ _ (by omega),w.clk_ok (by omega) (.inr rfl) (by omega),
      h₃ _ (by omega),w.half_eq (by omega) cond.2.2]
    simp only [decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  split
  · rename_i cond
    dsimp only
    rw [holds_union,holds_union,holds_neg,holds_neg,holds_pos,
      h₃ _ (by omega),w.clk_ok (by omega) (.inl rfl) (by omega),
      h₂ _ (by omega),w.third_eq (by omega) cond.2.2]
    simp only [decide_eq_false_iff_not,decide_eq_true_eq]
    omega
  exact holds_top

private theorem gate_ok (hr : r < 100) (hi : i ≤ 300) (ha : r%25 < 20) (hb : r%5 < 4)
    (hd : d = 2 ∨ d = 3) :
    (w.env (residue r i d) = true ∧ w.env (child r i d) = true) ↔
    d ∣ w.heap r (i+4) ∧ value u v (w.heap r (i+4)/d) = 0 := by
  let e := (d-i%d)%d
  have he : e < d := Nat.mod_lt _ (by omega)
  have hh := w.high r hr ha hb
  have legal : d ∣ w.heap r (i+4) ↔ w.center r%d = e := by
    unfold heap e
    rcases hd with rfl | rfl <;> omega
  let s := if d = 2 then r+5 else r+1
  let t := 154-150/d+(i+e)/d
  have hs : s < 100 := by unfold s; split <;> omega
  have ht : t ≤ 304 := by
    unfold t e
    rcases hd with rfl | rfl <;> omega
  rw [residue,child,w.clk_ok hr hd he,w.zero_ok hs ht,decide_eq_true_eq,← legal]
  apply and_congr_right
  intro dv
  have formula : w.heap s t = w.heap r (i+4)/d := by
    have := legal.mp dv
    unfold heap s t
    rcases hd with rfl | rfl
    · simp only [↓reduceIte,w.half_eq hr ha]
      omega
    · simp only [ite_eq_right (by decide : ¬3 = 2),w.third_eq hr hb]
      omega
  exact (by simp only [bit,point,decide_eq_true_eq,formula] :
    w.bit s t = true ↔ value u v (w.heap r (i+4)/d) = 0)

private theorem gates (hr : r < 100) (hi : i ≤ 300) (ha : r%25 < 20) (hb : r%5 < 4) :
    0 ∈ divValues u v (w.heap r (i+4)) ↔
      (w.env (residue r i 2) = true ∧ w.env (child r i 2) = true) ∨
      (w.env (residue r i 3) = true ∧ w.env (child r i 3) = true) := by
  rw [w.gate_ok hr hi ha hb (.inl rfl),w.gate_ok hr hi ha hb (.inr rfl)]
  have hi' := w.high r hr ha hb
  have hp : 0 < w.heap r (i+4) := by unfold heap; omega
  constructor
  · exact Tracks.gate_cases
  · rintro (⟨hd,hz⟩ | ⟨hd,hz⟩)
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,by omega,hd,rfl⟩,hz⟩
    · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,by omega,hd,rfl⟩,hz⟩

private theorem rule_ok {f : Env} {z a b e g s t : Nat} (j : Nat)
    (h : f z = true ↔ f b ≠ true ∧ f a ≠ true ∧
      ¬((f e = true ∧ f s = true) ∨ (f g = true ∧ f t = true))) :
    Holds f (rule z a b e g s t j) := by
  unfold rule
  repeat' first | split
  all_goals simp only [holds_union,holds_pos,holds_neg] <;> grind

private theorem row_ok (hr : r < 100) (i j : Nat) : Holds w.env (row u v r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i cond
  have hv := w.hv
  have hu := w.hu
  have h5 := w.h5
  have hi := w.high r hr (by omega) (by omega)
  have hm : v ≤ w.heap r (i+4) := by unfold heap; omega
  apply rule_ok
  rw [w.zero_ok hr (by omega),w.zero_ok hr (by omega),w.zero_ok hr (by omega),
    ← w.gates hr (by omega) (by omega) (by omega)]
  simp only [bit,point,ne_eq,decide_eq_true_eq,Tracks.real_zero_iff w.hu w.hv hm,
    show w.heap r (i+4)-u = w.heap r (i+4-u) by unfold heap; omega,
    show w.heap r (i+4)-v = w.heap r (i+4-v) by unfold heap; omega]

private theorem anchor_ok (i d : Nat) : Holds w.env (anchor i d) := by
  unfold anchor
  split
  · rename_i h
    have a := w.alignment i h.1
    rw [holds_pos,w.clk_ok (by omega) h.2 (by omega),w.eq_root _ (by omega),
      show 25*i/25 = i by omega,decide_eq_true_eq]
    rcases h.2 with rfl|rfl <;> omega
  exact holds_top

private theorem phase_ok (i d : Nat) : Holds w.env (phase i d) := by
  unfold phase
  split
  · rename_i h
    have a := w.alignment i h.1
    rw [holds_pos,w.clk_ok (by omega) h.2 (Nat.mod_lt _ (by omega)),w.at_six,decide_eq_true_eq]
    rcases h.2 with rfl|rfl <;> omega
  exact holds_top

private theorem flag_ok (hi : i < 36) : w.env (flag i) = true ↔
    ¬ (value u v (w.x 0+i) = 0 ↔ value u v (w.x 0+i+30) = 0) := by
  rw [flag,w.atom_ok _ (by omega),cell,ite_eq_left rfl,bne_iff_ne,
    ne_eq,Bool.eq_iff_iff,point,point,decide_eq_true_eq,decide_eq_true_eq]

private theorem any_ok : Holds w.env (any 36) := by
  obtain ⟨i,hi,bad⟩ := w.fail
  have active := (w.flag_ok hi).mpr bad
  have step (k : Nat) (hk : i < k) : Holds w.env (any k) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [any,holds_union,holds_pos]
      by_cases h : i = k
      · right; rwa [← h]
      exact .inl (ih (by omega))
  exact step _ hi

private theorem mismatch_ok (i j : Nat) : Holds w.env (mismatch i j) := by
  unfold mismatch
  split
  · exact holds_top
  rename_i lt
  have h := w.flag_ok (show i < 36 by omega)
  have first := (w.zero_ok (show 0 < 100 by decide) (show 154+i ≤ 304 by omega)).trans
    (w.root_bit _)
  have last := (w.zero_ok (show 0 < 100 by decide) (show 184+i ≤ 304 by omega)).trans
    (w.root_bit _)
  rw [show w.x 0+(154+i)-154 = w.x 0+i by omega] at first
  rw [show w.x 0+(184+i)-154 = w.x 0+i+30 by omega] at last
  split <;> simp only [holds_union,holds_neg,holds_pos,first,last,point,
    decide_eq_true_eq,decide_eq_false_iff_not] <;> grind

theorem satisfies (n : Nat) : Holds w.env (input u v n) := by
  unfold input
  dsimp only
  split
  · exact w.row_ok (by assumption) _ _
  split
  · exact w.clock_ok _ _
  split
  · exact w.anchor_ok _ _
  split
  · exact w.phase_ok _ _
  split
  · exact w.any_ok
  exact w.mismatch_ok _ _

end Board
end IMark.Long.Quad
