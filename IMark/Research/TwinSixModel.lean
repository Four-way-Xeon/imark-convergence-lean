import IMark.Research.TwinSixClause
import IMark.Research.Tracks

/-!
# Interpreting the modulo-six constraints

The local predicate `marked` samples the two flanks of a possible
five-step track. On each flank at least two out of four positions
must be zeros. This allows local deviations from a pure pattern.
-/

namespace IMark.Long.TwinSix

open Rank.Transfer.Check

def many (a b c d : Bool) : Bool :=
  (a && b) || (a && c) || (b && c) || (a && d) || (b && d) || (c && d)

def point (u v n : Nat) := decide (value u v n = 0)

def frequent (u v n : Nat) : Bool :=
  many (point u v (n-10)) (point u v (n-5)) (point u v n) (point u v (n+5))

def marked (u v n : Nat) : Bool := frequent u v (n-u) && frequent u v (n+u)

def clears (u v n : Nat) := value u v n ≠ 0 ∧ 0 ∉ divValues u v n

def Local (u v x : Nat) : Prop :=
  (∃ i, i < 5 ∧ marked u v (x+i) = true) ∧
  (marked u v x = true → marked u v (x+5) = true ∧ clears u v x)

structure Pair (u v : Nat) where
  x : Nat
  y : Nat
  hu : 0 < u
  hv : u < v
  h5 : u+v = 5
  hx : 200000 ≤ x
  hy : 200000 ≤ y
  ne : x%6 ≠ y%6
  same : ∀ i, i ≤ 304 → (value u v (x+i-154) = 0 ↔ value u v (y+i-154) = 0)
  fail : ¬ Local u v x

namespace Pair

variable {u v : Nat} (w : Pair u v) {r t i d : Nat}

def factor (r : Nat) := 2^(r/6%6)*3^(r%6)

def center (r : Nat) := (if r < 36 then w.x else w.y) / factor r

def heap (r t : Nat) := w.center r + t - 154

def bit (r t : Nat) := point u v (w.heap r t)

def cell (r t : Nat) : Bool :=
  if r = 72 then
    if t < 20 then frequent u v (w.x+t-2) else marked u v (w.x+(t-20))
  else if t < 310 then w.bit r t
  else if t < 312 then decide (w.center r%2 = t-310)
  else decide (w.center r%3 = t-312)

def env (n : Nat) := w.cell ((n-1)/320) ((n-1)%320)

private theorem atom_ok (r : Nat) (ht : t < 320) :
    w.env (atom r t) = w.cell r t := by
  unfold env atom
  congr 1 <;> omega

private theorem eq₀ : w.center 0 = w.x := by simp [center,factor]
private theorem eq₁ : w.center 36 = w.y := by simp [center,factor]

private theorem root_bit (t : Nat) : w.bit 0 t = point u v (w.x+t-154) := by
  unfold bit heap
  exact congrArg (fun n => point u v (n+t-154)) w.eq₀

private theorem next_bit (t : Nat) : w.bit 36 t = point u v (w.y+t-154) := by
  unfold bit heap
  exact congrArg (fun n => point u v (n+t-154)) w.eq₁

private theorem zero_ok (hr : r < 72) (ht : t ≤ 304) :
    w.env (zero r t) = w.bit r t := by
  unfold zero
  rw [w.atom_ok _ (by omega),cell,ite_eq_right (by split <;> omega),ite_eq_left (by omega)]
  have h : w.bit 0 t = w.bit 36 t := by
    rw [w.root_bit,w.next_bit]
    exact decide_eq_decide.mpr (w.same t ht)
  by_cases e : r = 36
  · exact (congrArg (fun k => w.bit k t) (ite_eq_left e)).trans
      (h.trans (congrArg (fun k => w.bit k t) e.symm))
  · exact congrArg (fun k => w.bit k t) (ite_eq_right e)

private theorem clk_ok (hr : r < 72) (hd : d = 2 ∨ d = 3) (ht : t < d) :
    w.env (clk r d t) = decide (w.center r%d = t) := by
  unfold clk
  rw [w.atom_ok _ (by split <;> omega),cell,ite_eq_right (by omega)]
  rcases hd with rfl | rfl
  · simp only [↓reduceIte,ite_eq_right (by omega : ¬310+t < 310),
      ite_eq_left (by omega : 310+t < 312),Nat.add_sub_cancel_left]
  · simp only [ite_eq_right (by decide : ¬3 = 2),ite_eq_right (by omega : ¬312+t < 310),
      ite_eq_right (by omega : ¬312+t < 312),Nat.add_sub_cancel_left]

private theorem high (r : Nat) (ha : r%36 < 30) (hb : r%6 < 5) : 154 ≤ w.center r := by
  have bound : 0 < factor r ∧ factor r ≤ 1296 := by
    unfold factor
    exact ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)),
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : r/6%6 ≤ 4))
        (Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : r%6 ≤ 4))⟩
  apply (Nat.le_div_iff_mul_le bound.1).mpr
  have := w.hx
  have := w.hy
  split <;> omega

private theorem half_eq (hr : r < 72) (ok : r%36 < 30) :
    w.center (r+6) = w.center r / 2 := by
  have fact : ∀ a : Fin 72, a.val%36 < 30 → factor (a.val+6) = factor a.val*2 :=
    by decide +kernel
  rw [center,center,fact ⟨r,hr⟩ ok,Nat.div_div_eq_div_mul]
  split <;> split <;> first | rfl | omega

private theorem third_eq (hr : r < 72) (ok : r%6 < 5) :
    w.center (r+1) = w.center r / 3 := by
  have fact : ∀ a : Fin 72, a.val%6 < 5 → factor (a.val+1) = factor a.val*3 :=
    by decide +kernel
  rw [center,center,fact ⟨r,hr⟩ ok,Nat.div_div_eq_div_mul]
  split <;> split <;> first | rfl | omega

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

private theorem gate_ok (hr : r < 72) (hi : i ≤ 300) (ha : r%36 < 30) (hb : r%6 < 5)
    (hd : d = 2 ∨ d = 3) :
    (w.env (residue r i d) = true ∧ w.env (child r i d) = true) ↔
    d ∣ w.heap r (i+4) ∧ value u v (w.heap r (i+4)/d) = 0 := by
  let e := (d-i%d)%d
  have he : e < d := Nat.mod_lt _ (by omega)
  have hh := w.high r ha hb
  have legal : d ∣ w.heap r (i+4) ↔ w.center r%d = e := by
    unfold heap e
    rcases hd with rfl | rfl <;> omega
  let s := if d = 2 then r+6 else r+1
  let t := 154-150/d+(i+e)/d
  have hs : s < 72 := by unfold s; split <;> omega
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

private theorem gates (hr : r < 72) (hi : i ≤ 300) (ha : r%36 < 30) (hb : r%6 < 5) :
    0 ∈ divValues u v (w.heap r (i+4)) ↔
      (w.env (residue r i 2) = true ∧ w.env (child r i 2) = true) ∨
      (w.env (residue r i 3) = true ∧ w.env (child r i 3) = true) := by
  rw [w.gate_ok hr hi ha hb (.inl rfl),w.gate_ok hr hi ha hb (.inr rfl)]
  have hi' := w.high r ha hb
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

private theorem row_ok (hr : r < 72) (i j : Nat) : Holds w.env (row u v r i j) := by
  unfold row
  split
  · exact holds_top
  rename_i cond
  have hv := w.hv
  have hu := w.hu
  have h5 := w.h5
  have hi := w.high r (by omega) (by omega)
  have hm : v ≤ w.heap r (i+4) := by unfold heap; omega
  apply rule_ok
  rw [w.zero_ok hr (by omega),w.zero_ok hr (by omega),w.zero_ok hr (by omega),
    ← w.gates hr (by omega) (by omega) (by omega)]
  simp only [bit,point,ne_eq,decide_eq_true_eq,Tracks.real_zero_iff w.hu w.hv hm,
    show w.heap r (i+4)-u = w.heap r (i+4-u) by unfold heap; omega,
    show w.heap r (i+4)-v = w.heap r (i+4-v) by unfold heap; omega]

private theorem different_ok (i : Nat) : Holds w.env (different i) := by
  simp only [different,holds_union,holds_neg,
    w.clk_ok (by decide : 0 < 72) (.inl rfl) (by omega : i%2 < 2),
    w.clk_ok (by decide : 36 < 72) (.inl rfl) (by omega : i%2 < 2),
    w.clk_ok (by decide : 0 < 72) (.inr rfl) (by omega : i%3 < 3),
    w.clk_ok (by decide : 36 < 72) (.inr rfl) (by omega : i%3 < 3),
    w.eq₀,w.eq₁,decide_eq_false_iff_not]
  have := w.ne
  omega

private theorem two_ok {f : Env} {z a b c d : Nat} (j : Nat)
    (h : f z = many (f a) (f b) (f c) (f d)) : Holds f (two z a b c d j) := by
  unfold two
  repeat' first | split
  all_goals simp only [holds_union,holds_pos,holds_neg,h,many] <;> grind

private theorem duo_ok (hi : i ≤ 9) :
    w.env (duo i) = frequent u v (w.x+i-2) := by
  rw [duo,w.atom_ok _ (by omega),cell,ite_eq_left rfl,ite_eq_left (by omega)]

private theorem flag_ok (hi : i ≤ 5) :
    w.env (flag i) = marked u v (w.x+i) := by
  rw [flag,w.atom_ok _ (by omega),cell,ite_eq_left rfl,ite_eq_right (by omega),
    Nat.add_sub_cancel_left]

private theorem sample_ok (i j : Nat) : Holds w.env (sample i j) := by
  unfold sample
  split
  · exact holds_top
  rename_i hi
  apply two_ok
  rw [w.duo_ok (by omega),w.zero_ok (by decide) (by omega),w.zero_ok (by decide) (by omega),
    w.zero_ok (by decide) (by omega),w.zero_ok (by decide) (by omega)]
  rw [frequent,w.root_bit,w.root_bit,w.root_bit,w.root_bit]
  have := w.hx
  rw [show w.x+(142+i)-154 = w.x+i-2-10 by omega,
    show w.x+(147+i)-154 = w.x+i-2-5 by omega,
    show w.x+(152+i)-154 = w.x+i-2 by omega,
    show w.x+(157+i)-154 = w.x+i-2+5 by omega]

private theorem marker_ok (i j : Nat) : Holds w.env (marker u i j) := by
  unfold marker
  split
  · exact holds_top
  rename_i hi
  have hu := w.hu
  have hv := w.hv
  have h5 := w.h5
  have hx := w.hx
  have h : w.env (flag i) = (w.env (duo (i+2-u)) && w.env (duo (i+2+u))) := by
    rw [w.flag_ok (by omega),w.duo_ok (by omega),w.duo_ok (by omega),marked,
      show w.x+(i+2-u)-2 = w.x+i-u by omega,show w.x+(i+2+u)-2 = w.x+i+u by omega]
  split
  · simp only [holds_union,holds_pos,holds_neg,h]; grind
  split
  · simp only [holds_union,holds_pos,holds_neg,h]; grind
  split
  · simp only [holds_union,holds_pos,holds_neg,h]; grind
  split
  · rename_i lt
    rw [holds_union,holds_neg,holds_pos,w.flag_ok (by omega),w.flag_ok (by decide),Nat.add_zero]
    by_cases h₀ : marked u v w.x = true
    · exact .inr h₀
    left
    apply Bool.eq_false_iff.mpr
    intro hh
    exact w.fail ⟨⟨i,lt,hh⟩,fun hn => (h₀ hn).elim⟩
  exact holds_top

private theorem failure_ok (i : Nat) : Holds w.env (failure i) := by
  have h : marked u v w.x = true → marked u v (w.x+5) = true →
      value u v w.x = 0 ∨ 0 ∈ divValues u v w.x := by
    intro h₀ h₅
    by_cases hz : value u v w.x = 0
    · exact .inl hz
    right
    apply Classical.byContradiction
    intro hn
    exact w.fail ⟨⟨0,by decide,by simpa using h₀⟩,fun _ => ⟨h₅,hz,hn⟩⟩
  have g := w.gates (by decide : 0 < 72) (by decide : 150 ≤ 300)
    (by decide) (by decide)
  have z := w.zero_ok (by decide : 0 < 72) (by decide : 154 ≤ 304)
  have hpos : w.heap 0 (150+4) = w.x := by
    unfold heap
    rw [w.eq₀,show 150+4 = 154 by rfl,Nat.add_sub_cancel]
  rw [hpos] at g
  rw [w.root_bit,Nat.add_sub_cancel] at z
  unfold failure
  simp only [holds_union,holds_pos,holds_neg,w.flag_ok (by decide : 0 ≤ 5),
    w.flag_ok (by decide : 5 ≤ 5),Nat.add_zero,z,point,decide_eq_true_eq]
  rw [g] at h
  split <;> split <;> grind

theorem satisfies (n : Nat) : Holds w.env (input u v n) := by
  unfold input
  dsimp only
  split
  · exact w.row_ok (by assumption) _ _
  split
  · exact w.clock_ok _ _
  split
  · exact w.different_ok _
  split
  · exact w.sample_ok _ _
  split
  · exact w.marker_ok _ _
  · exact w.failure_ok _

end Pair
end IMark.Long.TwinSix
