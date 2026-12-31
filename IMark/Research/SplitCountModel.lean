import IMark.Research.SplitCountClause
import IMark.Research.Density

/-!
# Interpreting the comparison clauses

The rows with indices 0 and 1 have the same division followers
but their subtraction followers come from their own trajectories.
The older entries in these two rows need not be valid game values.
-/

namespace IMark.Long.SplitCount

open Rank.Transfer.Check Tracks Density

variable {s : Spec} {d i j r q e n m : Nat} {f g : Nat → Nat}

/-- A unit cost for an incorrect outcome or a disagreement. -/
def mismatch (f g : Nat → Nat) (x : Nat) : Nat :=
  if f x = 0 ↔ g x = 0 then 0 else 1

def errors (f g : Nat → Nat) (a n : Nat) := total (mismatch f g) a n

/-- Both trajectories continue to disagree in each of the
displayed history windows, including the last one. -/
structure Panel (s : Spec) where
  ok : s.Valid
  base : Nat
  aligned : s.width ∣ base
  large : 108 ≤ base
  f : Nat → Nat
  g : Nat → Nat
  rule : ∀ t, base ≤ t → ∀ h, h = f ∨ h = g →
    (h t = 0 ↔ h (t-s.v) ≠ 0 ∧ h (t-s.u) ≠ 0 ∧ 0 ∉ divValues s.u s.v t)
  diff : ∀ t, t ≤ s.offset+s.width → ∃ k, k < s.v ∧ ¬ (f (base+t+k) = 0 ↔ g (base+t+k) = 0)

namespace Panel
variable (x : Panel s)

def heap (d i : Nat) := x.base/den d - 4 + i

def game (d : Nat) :=
  if d = 0 then x.f else if d = 1 then x.g else value s.u s.v

/-- The first 29 rows contain just game values and mismatches.
A second panel or an error counter may occupy the remaining atoms. -/
def extend (remaining : Env) (b : Nat) : Bool :=
  let t := b-1
  if t < 28*256 then decide (x.game (t/256) (x.heap (t/256) (t%256)) = 0)
  else if t < 29*256 then
    decide (¬ (x.f (x.base-4+t%256) = 0 ↔ x.g (x.base-4+t%256) = 0))
  else remaining (t-29*256+1)

variable (tail : Env)

theorem read (hd : d ≤ 27) (hi : i < 256) :
    x.extend tail (col d i) = decide (x.game d (x.heap d i) = 0) := by
  simp only [extend,col,ite_eq_left (by omega : 1+256*d+i-1 < 28*256),
    show (1+256*d+i-1)/256 = d by omega,show (1+256*d+i-1)%256 = i by omega]

theorem read_err (hi : i < 256) :
    x.extend tail (err i) = decide (¬ (x.f (x.base-4+i) = 0 ↔ x.g (x.base-4+i) = 0)) := by
  simp only [extend,err,ite_eq_right (by omega : ¬ 1+28*256+i-1 < 28*256),
    ite_eq_left (by omega : 1+28*256+i-1 < 29*256), show (1+28*256+i-1)%256 = i by omega]

private theorem safe (hd : d ≤ 27) : 4 ≤ x.base/den d := by
  have pos : 0 < den d := by unfold den;omega
  have := x.large
  rw [Nat.le_div_iff_mul_le pos]
  unfold den
  omega

theorem heap_eq (hd : d ≤ 27) (hi : 4 ≤ i) :
    x.heap d i = x.base/den d+(i-4) := by
  have := x.safe hd
  unfold heap
  omega

private theorem parent_dvd (_he : e = 2 ∨ e = 3) (h : parent d e ∣ s.width) :
    e ∣ x.base/den d :=
  Nat.dvd_div_of_mul_dvd (Nat.dvd_trans h x.aligned)

private theorem gate_ok (hd : d ≤ 27) (hi : 4 ≤ i) (he : e = 2 ∨ e = 3)
    (h : s.known d i e) (dv : e ∣ x.heap d i) : s.reads d i e := by
  have hv : parent d e ∣ s.width := by
    rcases h with h|h
    · have hh : den (parent d e) = parent d e := by
        unfold parent den;rcases he with rfl|rfl <;> omega
      exact hh ▸ h.2
    exact h.1
  rw [x.heap_eq hd hi] at dv
  have got := (Nat.dvd_add_right (x.parent_dvd he hv)).mp dv
  exact ⟨h.resolve_right (fun z => z.2 got),got⟩

private theorem row_rule (hd : d ≤ 27) (hl : 4 ≤ i) :
    x.game d (x.heap d i) = 0 ↔ x.game d (x.heap d i-s.v) ≠ 0 ∧
      x.game d (x.heap d i-s.u) ≠ 0 ∧ 0 ∉ divValues s.u s.v (x.heap d i) := by
  have row := x.ok.1
  rw [x.heap_eq hd hl]
  rcases Nat.eq_zero_or_pos d with h|h
  · subst d
    rw [game,ite_eq_left rfl]
    apply x.rule _ _ _ (.inl rfl)
    simp [den]
  by_cases h' : d = 1
  · subst d
    rw [game,ite_eq_right (by decide : ¬ 1 = 0),ite_eq_left rfl]
    apply x.rule _ _ _ (.inr rfl)
    simp [den]
  rw [game,ite_eq_right (by omega : ¬ d = 0),ite_eq_right h']
  have := x.safe hd
  exact real_zero_iff (by omega) (by omega) (by omega)

private theorem divisibility (h : s.reads d i e) (he : e = 2 ∨ e = 3) :
    e ∣ x.base/den d := by
  have h₀ := h.1.2
  have hh : den (parent d e) = parent d e := by
    unfold parent den; rcases he with rfl|rfl <;> omega
  exact x.parent_dvd he (by rwa [hh] at h₀)

theorem at_quotient (hd : d ≤ 27) (hl : 4 ≤ i) (hi : i < 256)
    (h : s.reads d i e) (he : e = 2 ∨ e = 3) :
    x.extend tail (col (parent d e) (before i e)) =
      decide (value s.u s.v (x.heap d i/e) = 0) := by
  have gt : 1 < parent d e := by unfold parent den; rcases he with rfl|rfl <;> omega
  have limit : before i e < 256 := by unfold before;rcases he with rfl|rfl <;> omega
  have eq : den (parent d e) = den d*e := by rw [den, Nat.max_eq_left (by omega)];rfl
  have dv := x.divisibility h he
  have p : x.heap (parent d e) (before i e) = x.heap d i/e := by
    rw [x.heap_eq (i := before i e) h.1.1 (Nat.le_add_right _ _),x.heap_eq hd hl,eq,← Nat.div_div_eq_div_mul]
    unfold before
    rcases he with rfl|rfl <;> omega
  rw [x.read tail h.1.1 limit,p,game,ite_eq_right (by omega : ¬ parent d e = 0),
    ite_eq_right (by omega : ¬ parent d e = 1)]

private theorem excludes (hd : d ≤ 27) (hl : 4 ≤ i) (h : s.reads d i e)
    (he : e = 2 ∨ e = 3) (hz : x.game d (x.heap d i) = 0) :
    value s.u s.v (x.heap d i/e) ≠ 0 := by
  have dv : e ∣ x.heap d i := by rw [x.heap_eq hd hl];exact Nat.dvd_add (x.divisibility h he) h.2
  have hh : 4 ≤ x.heap d i := by unfold heap; omega
  intro hb
  exact ((x.row_rule hd hl).mp hz).2.2
    (List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨e,by simp [he],by omega,by omega,dv,rfl⟩,hb⟩)

theorem play_ok (d i j : Nat) : Holds (x.extend tail) (s.play d i j) := by
  unfold Spec.play
  split
  · rename_i h
    obtain ⟨hd,hl,hr⟩ := h
    have hh := x.ok.1
    have e₂ : x.heap d (i-s.u) = x.heap d i-s.u := (Nat.add_sub_assoc (by omega) _).symm
    have e₃ : x.heap d (i-s.v) = x.heap d i-s.v := (Nat.add_sub_assoc (by omega) _).symm
    have hp := x.read tail hd.1 (show i < 256 by omega)
    split
    · rename_i h
      simp only [holds_union,holds_pos,hp,x.read tail hd.1 (by omega : i-s.u < 256),
        x.read tail hd.1 (by omega : i-s.v < 256),decide_eq_true_eq,e₂,e₃]
      by_cases ht : x.game d (x.heap d i) = 0
      · exact .inl (.inl (.inl (.inl ht)))
      by_cases hu : x.game d (x.heap d i-s.u) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : x.game d (x.heap d i-s.v) = 0
      · exact .inl (.inl (.inr hv))
      have gate : 0 ∈ divValues s.u s.v (x.heap d i) :=
        Classical.byContradiction fun e => ht ((x.row_rule hd.1 hl).mpr ⟨hv,hu,e⟩)
      rcases gate_cases gate with ⟨he,hz⟩|⟨he,hz⟩
      · have hn := x.gate_ok hd.1 hl (.inl rfl) h.2.1 he
        left;right
        rwa [ite_eq_left hn,holds_pos,x.at_quotient tail hd.1 hl hr hn (.inl rfl),decide_eq_true_eq]
      have hn := x.gate_ok hd.1 hl (.inr rfl) h.2.2 he
      right
      rwa [ite_eq_left hn,holds_pos,x.at_quotient tail hd.1 hl hr hn (.inr rfl),decide_eq_true_eq]
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.read tail hd.1 (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : x.game d (x.heap d i) = 0
      · exact .inr ((x.row_rule hd.1 hl).mp hz).2.1
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.read tail hd.1 (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : x.game d (x.heap d i) = 0
      · exact .inr ((x.row_rule hd.1 hl).mp hz).1
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,hp,x.at_quotient tail hd.1 hl hr h.2 (.inl rfl),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : x.game d (x.heap d i) = 0
      · exact .inr (x.excludes hd.1 hl h.2 (.inl rfl) hz)
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,hp,x.at_quotient tail hd.1 hl hr h.2 (.inr rfl),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : x.game d (x.heap d i) = 0
      · exact .inr (x.excludes hd.1 hl h.2 (.inr rfl) hz)
      exact .inl hz
    exact holds_top
  exact holds_top
private theorem some_ok {l k : Nat} (hk : k < l) (hit : x.extend tail (err (i+k)) = true) :
    Holds (x.extend tail) (someError i l) := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [someError,holds_union,holds_pos]
    by_cases e : k = l
    · exact .inr (e ▸ hit)
    exact .inl (ih (by omega))

theorem compare_ok (i t : Nat) : Holds (x.extend tail) (s.compare i t) := by
  unfold Spec.compare
  split
  · rename_i h
    have f : x.extend tail (col 0 i) = decide (x.f (x.base-4+i) = 0) := by
      rw [x.read tail (by decide) h.2]
      simp [heap,game,den]
    have g : x.extend tail (col 1 i) = decide (x.g (x.base-4+i) = 0) := by
      rw [x.read tail (by decide) h.2]
      simp [heap,game,den]
    split
    · simp only [holds_union,holds_neg,f,g,x.read_err tail h.2,decide_eq_false_iff_not]
      grind
    · simp only [holds_union,holds_neg,holds_pos,f,g,x.read_err tail h.2,decide_eq_false_iff_not,
        decide_eq_true_eq]
      grind
    · simp only [holds_union,holds_neg,holds_pos,f,g,x.read_err tail h.2,decide_eq_false_iff_not,
        decide_eq_true_eq]
      grind
    · simp only [holds_union,holds_neg,holds_pos,f,g,x.read_err tail h.2,decide_eq_false_iff_not,
        decide_eq_true_eq]
      grind
    · split
      · rename_i hl
        obtain ⟨k,hk,z⟩ := x.diff (i-4) (by omega)
        have : s.offset+s.width+s.v+4 ≤ 256 := x.ok.2.2.1
        have := x.large
        apply x.some_ok tail hk
        rw [x.read_err tail (by omega),decide_eq_true_eq,show x.base-4+(i+k) =
          x.base+(i-4)+k by omega]
        exact z
      exact holds_top
    exact holds_top
  exact holds_top

end Panel

/-- Only the comparison with a numerical quota needs the final hypothesis. -/
structure Diagram (s : Spec) extends Panel s where
  small : errors f g (base+s.offset) s.width ≤ s.width/2

namespace Diagram
variable (x : Diagram s)

def padded (k : Nat) : Nat :=
  if k < s.width then mismatch x.f x.g (x.base+s.offset+k) else 0

def counter (b : Nat) : Bool :=
  let a := b-1
  let w := 2^(a/128)
  decide (a%128%w+1 ≤ total x.padded (a%128/w*w) w)

def env : Env := x.extend x.counter

theorem read_err (hi : i < 256) :
    x.env (err i) = decide (¬ (x.f (x.base-4+i) = 0 ↔ x.g (x.base-4+i) = 0)) :=
  x.toPanel.read_err x.counter hi

theorem read_ge (endpt : (q+1)*2^j ≤ 128) (lo : 0 < r) (hi : r ≤ 2^j) :
    x.env (ge j q r) = decide (r ≤ total x.padded (q*2^j) (2^j)) := by
  let w := 2^j
  let a := q*w+(r-1)
  have pos : 0 < w := Nat.pow_pos (by decide)
  have h : a < 128 := by
    unfold a w
    rw [Nat.succ_mul] at endpt
    omega
  have d : a/w = q := by
    unfold a
    rw [Nat.mul_comm q, Nat.add_comm, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt
      (show r-1 < w by unfold w;omega), Nat.zero_add]
  have rem : a%w+1 = r := by
    unfold a
    rw [Nat.mul_comm q,Nat.add_comm (w*q),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt
      (show r-1 < w by unfold w;omega)]
    omega
  have A : ge j q r - 1 = 29*256+128*j+a := by unfold ge a w;omega
  unfold env Panel.extend
  simp only [A,counter,Nat.add_sub_cancel,ite_eq_right (by omega : ¬ 29*256+128*j+a < 28*256),
    ite_eq_right (by omega : ¬ 29*256+128*j+a < 29*256),
    show (29*256+128*j+a-29*256)/128 = j by omega,
    show (29*256+128*j+a-29*256)%128 = a by omega]
  change decide (a%w+1 ≤ total x.padded (a/w*w) w) = _
  rw [rem,d]

theorem leaf_ok (i : Nat) : Holds x.env (s.leaf i) := by
  unfold Spec.leaf
  split
  · rename_i hi
    have bound := x.ok.2.2.1
    have hs := x.ok.2.2.2.2
    have upper : 2^s.depth ≤ 2^7 := Nat.pow_le_pow_right (by decide) x.ok.2.2.2.1
    have large := x.large
    rw [holds_union,holds_neg,holds_pos,x.read_err (by omega),x.read_ge (by omega)
      (by decide) (by decide),decide_eq_false_iff_not,decide_eq_true_eq]
    have eq : x.base-4+(4+s.offset+i) = x.base+s.offset+i := by omega
    simp only [eq,Nat.pow_zero,Nat.mul_one,total,padded,ite_eq_left hi,mismatch]
    split <;> simp_all
  exact holds_top

private theorem join_count :
    total x.padded (q*2^(j+1)) (2^(j+1)) =
    total x.padded (2*q*2^j) (2^j)+total x.padded ((2*q+1)*2^j) (2^j) := by
  rw [Nat.pow_succ,show q*(2^j*2) = 2*q*2^j by ac_rfl, Nat.mul_two, total_add,
    Nat.add_mul (2*q) 1, Nat.one_mul]

theorem combine_ok (j q l r : Nat) : Holds x.env (Spec.combine j q l r) := by
  unfold Spec.combine
  split
  · rename_i h
    obtain ⟨_,size,hl,hr,plus⟩ := h
    have w : (2*q+1+1)*2^j ≤ 128 := by
      rwa [show 2*q+1+1 = (q+1)*2 by omega,Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
    have z : (2*q+1)*2^j ≤ 128 :=
      Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) w
    rw [holds_union,holds_union,holds_pos,x.read_ge size plus
      (by rw [Nat.pow_succ];omega),decide_eq_true_eq,x.join_count]
    by_cases a : l ≤ total x.padded (2*q*2^j) (2^j)
    · by_cases b : r ≤ total x.padded ((2*q+1)*2^j) (2^j)
      · exact .inr (Nat.add_le_add a b)
      have pos : 0 < r := by omega
      left;right
      rwa [ite_eq_left pos,holds_neg,x.read_ge w pos hr,decide_eq_false_iff_not]
    have pos : 0 < l := by omega
    left;left
    rwa [ite_eq_left pos,holds_neg,x.read_ge z pos hl,decide_eq_false_iff_not]
  exact holds_top

private theorem actual_count (bound : i+j ≤ s.width) :
    total x.padded i j = total (mismatch x.f x.g) (x.base+s.offset+i) j := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [total,total,padded,ite_eq_left (by omega : i < s.width),ih (by omega)]
    simp only [Nat.add_assoc]

private theorem tail_zero (lo : s.width ≤ i) (k : Nat) : total x.padded i k = 0 := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [total,padded,ite_eq_right (by omega : ¬i < s.width),ih (by omega),Nat.zero_add]

theorem goal : Holds x.env (neg (ge s.depth 0 (s.width/2+1))) := by
  have hs := x.ok.2.2.2.2
  have size : (0+1)*2^s.depth ≤ 128 := by
    rw [Nat.one_mul]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) x.ok.2.2.2.1
  have good := x.ok.2.1
  rw [holds_neg,x.read_ge size (by omega) (by omega),decide_eq_false_iff_not,Nat.zero_mul]
  have equal : total x.padded 0 (2^s.depth) = errors x.f x.g (x.base+s.offset) s.width := by
    rw [show 2^s.depth = s.width+(2^s.depth-s.width) by omega,
        total_add,x.actual_count (by omega),x.tail_zero (by omega)]
    simp [errors]
  rw [equal]
  have := x.small
  omega

theorem valid (k : Nat) : Holds x.env (s.input k) := by
  unfold Spec.input
  dsimp only
  split
  · exact x.play_ok x.counter _ _ _
  split
  · exact x.compare_ok x.counter _ _
  split
  · exact x.leaf_ok _
  split
  · exact x.goal
  exact x.combine_ok _ _ _ _

end Diagram
end IMark.Long.SplitCount
