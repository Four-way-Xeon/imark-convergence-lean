import IMark.Research.HalfTilesClause
import IMark.Research.Tiles

/-!
# Soundness of the half-scale test

The variable for row d and column i denotes the true outcome at B/d+i.
Only products d·e dividing 288 are used to infer a quotient address.
-/

namespace IMark.Long.HalfTiles.Plan

open Tiles Density Tracks Rank.Transfer.Check

def Covered (g : Plan) (a : Nat) : Prop :=
  ∀ i, i < g.quota → ∃ j, j < 2 ∧ value g.u g.v (a+g.slot i j) = 0

structure Failure (g : Plan) where
  valid : g.Valid
  base : Nat
  aligned : 288 ∣ base
  tiles : ∀ i, i < 62 → Piece g.u (value g.u g.v) (base+1260+30*i)
  fails : ¬ g.Covered (base/2+720)

namespace Failure

variable {g : Plan} (x : Failure g) {d i e j n : Nat}

def heap (d i : Nat) := x.base/d+i

def hit (i j : Nat) := value g.u g.v (x.base/2+720+g.slot i j)

def env (a : Nat) : Bool :=
  let t := a-1
  if t < 512 then decide (x.hit t 0 ≠ 0 ∧ x.hit t 1 ≠ 0)
  else if t < 4608 then decide (value g.u g.v (x.heap 1 (t-512)) = 0)
  else if t < 6656 then decide (value g.u g.v (x.heap 2 (t-4608)) = 0)
  else decide (value g.u g.v (x.heap (den ((t-6656)%16)) ((t-6656)/16)) = 0)

private theorem lookup (hd : Active d) (h₁ : d ≠ 1) (h₂ : d ≠ 2) :
    tag d < 16 ∧ den (tag d) = d := by
  have ht : ∀ k : Fin 145, Active k.val → k.val ≠ 1 → k.val ≠ 2 →
      tag k.val < 16 ∧ den (tag k.val) = k.val := by decide +kernel
  exact ht ⟨d,by have := hd.1;omega⟩ hd h₁ h₂

private def width (d : Nat) := if d = 2 then 2048 else 4096

private theorem at_bit (hd : Active d) (hi : i < width d) :
    x.env (bit d i) = decide (value g.u g.v (x.heap d i) = 0) := by
  unfold width at hi
  by_cases h₁ : d = 1
  · subst d
    change i < 4096 at hi
    rw [bit,ite_eq_left rfl,env,
      ite_eq_right (by omega : ¬1+512+i-1 < 512),ite_eq_left (by omega : 1+512+i-1 < 4608),
      show 1+512+i-1-512=i by omega]
  by_cases h₂ : d = 2
  · subst d
    change i < 2048 at hi
    rw [bit,ite_eq_right h₁,ite_eq_left rfl,env,
      ite_eq_right (by omega : ¬1+4608+i-1 < 512),ite_eq_right (by omega : ¬1+4608+i-1 < 4608),
      ite_eq_left (by omega : 1+4608+i-1 < 6656),show 1+4608+i-1-4608=i by omega]
  obtain ⟨hl,he⟩ := lookup hd h₁ h₂
  simp only [bit,ite_eq_right h₁,ite_eq_right h₂,env,
    ite_eq_right (by omega : ¬1+6656+16*i+tag d-1 < 512),
    ite_eq_right (by omega : ¬1+6656+16*i+tag d-1 < 4608),
    ite_eq_right (by omega : ¬1+6656+16*i+tag d-1 < 6656),
    show (1+6656+16*i+tag d-1-6656)%16=tag d by omega,
    show (1+6656+16*i+tag d-1-6656)/16=i by omega,he]

private theorem gate_ok (hr : resolved d i e) (hd : e ∣ x.heap d i) : need d i e := by
  have ha : d*e ∣ 288 := hr.elim (fun h => h.2) And.left
  have h := Nat.dvd_div_of_mul_dvd (Nat.dvd_trans ha x.aligned)
  have hi := (Nat.dvd_add_right h).mp hd
  exact ⟨hr.resolve_right (fun bad => bad.2 hi),hi⟩

private theorem at_quotient (hi : i < 4096) (h : need d i e) (he : e = 2 ∨ e = 3) :
    x.env (bit (d*e) (i/e)) = decide (value g.u g.v (x.heap d i/e) = 0) := by
  have ht := Nat.dvd_div_of_mul_dvd (Nat.dvd_trans h.1.2 x.aligned)
  have hq : x.heap (d*e) (i/e) = x.heap d i/e := by
    unfold heap
    rw [← Nat.div_div_eq_div_mul]
    rcases he with rfl|rfl <;> omega
  have hlt : i/e < width (d*e) := by
    unfold width
    rcases he with rfl|rfl <;> split <;> omega
  rw [x.at_bit h.1 hlt,hq]

private theorem excludes (hi : 4 ≤ i) (h : need d i e) (he : e = 2 ∨ e = 3)
    (hz : value g.u g.v (x.heap d i) = 0) : value g.u g.v (x.heap d i/e) ≠ 0 := by
  have hq := Nat.dvd_div_of_mul_dvd (Nat.dvd_trans h.1.2 x.aligned)
  have hd : e ∣ x.heap d i := Nat.dvd_add hq h.2
  have hh : 4 ≤ x.heap d i := Nat.le_trans hi (Nat.le_add_left _ _)
  apply quotient_ne he (by rcases he with rfl|rfl <;> omega)
  rwa [Nat.mul_div_cancel' hd]

private theorem play_ok (d i j : Nat) : Holds x.env (g.play d i j) := by
  unfold play
  split
  · rename_i h
    obtain ⟨hd,hl,hr⟩ := h
    have hh := x.valid.row
    unfold Density.Row at hh
    have hu : 0 < g.u := by omega
    have hv : g.u < g.v := by omega
    have hvi : g.v ≤ i := by omega
    have ha : g.v ≤ x.heap d i := Nat.le_trans hvi (Nat.le_add_left _ _)
    have e₂ : x.heap d (i-g.u) = x.heap d i-g.u := (Nat.add_sub_assoc (by omega) _).symm
    have e₃ : x.heap d (i-g.v) = x.heap d i-g.v := (Nat.add_sub_assoc (by omega) _).symm
    have hw : i < width d := by
      unfold width
      unfold capacity at hr
      repeat' split at hr
      all_goals split <;> omega
    have ht : i < 4096 := by unfold width at hw;split at hw <;> omega
    have hp := x.at_bit hd hw
    split
    · rename_i h
      simp only [holds_union,holds_pos,hp,x.at_bit hd (by omega : i-g.u < width d),
        x.at_bit hd (by omega : i-g.v < width d),decide_eq_true_eq,e₂,e₃]
      by_cases hp₀ : value g.u g.v (x.heap d i) = 0
      · exact .inl (.inl (.inl (.inl hp₀)))
      by_cases hu : value g.u g.v (x.heap d i-g.u) = 0
      · exact .inl (.inl (.inl (.inr hu)))
      by_cases hv : value g.u g.v (x.heap d i-g.v) = 0
      · exact .inl (.inl (.inr hv))
      rcases gate_cases (gate_of_ne (by omega) (by omega) ha hp₀ hv hu) with ⟨he,hz⟩|⟨he,hz⟩
      · have hn := x.gate_ok h.2.1 he
        left;right
        rwa [ite_eq_left hn,holds_pos,x.at_quotient ht hn (.inl rfl),decide_eq_true_eq]
      have hn := x.gate_ok h.2.2 he
      right
      rwa [ite_eq_left hn,holds_pos,x.at_quotient ht hn (.inr rfl),decide_eq_true_eq]
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.at_bit hd (by omega),e₂,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value g.u g.v (x.heap d i) = 0
      · exact .inr (sub_u_ne hu (by omega) hz)
      exact .inl hz
    split
    · rw [holds_union,holds_neg,holds_neg,hp,x.at_bit hd (by omega),e₃,
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value g.u g.v (x.heap d i) = 0
      · exact .inr (sub_v_ne (by omega) ha hz)
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,hp,x.at_quotient ht h.2 (.inl rfl),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value g.u g.v (x.heap d i) = 0
      · exact .inr (x.excludes hl h.2 (.inl rfl) hz)
      exact .inl hz
    split
    · rename_i h
      rw [holds_union,holds_neg,holds_neg,hp,x.at_quotient ht h.2 (.inr rfl),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : value g.u g.v (x.heap d i) = 0
      · exact .inr (x.excludes hl h.2 (.inr rfl) hz)
      exact .inl hz
    exact holds_top
  exact holds_top

private theorem at_loss (hi : i < g.quota) :
    x.env (loss i) = decide (x.hit i 0 ≠ 0 ∧ x.hit i 1 ≠ 0) := by
  have := x.valid.size
  rw [loss,env,show 1+i-1=i by omega,ite_eq_left (by omega : i < 512)]

private theorem expect_ok (hn : n < 1860) :
    Holds x.env (expect (1260+n) (kind g.u (n%30))) := by
  have h := x.tiles (n/30) (by omega) (n%30) (by omega)
  rw [show x.base+1260+30*(n/30)+n%30=x.base+(1260+n) by omega] at h
  have hd : Active 1 := ⟨by decide,by decide⟩
  have hy := x.at_bit hd (show 1260+n < width 1 by simp [width];omega)
  rw [heap,Nat.div_one] at hy
  cases he : kind g.u (n%30) with
  | free => exact holds_top
  | present =>
    rw [he,Kind.allows] at h
    rwa [expect,holds_pos,hy,decide_eq_true_eq]
  | absent =>
    rw [he,Kind.allows] at h
    rwa [expect,holds_neg,hy,decide_eq_false_iff_not]
  | opposite d =>
    rw [he,Kind.allows] at h
    have h₁ : d ≤ 4 := by
      unfold kind at he
      repeat' split at he
      all_goals cases he <;> decide
    have hz := x.at_bit hd (show 1260+n-d < width 1 by simp [width];omega)
    rw [heap,Nat.div_one,← Nat.add_sub_assoc (by omega)] at hz
    rw [expect,holds_union,holds_pos,holds_pos,hy,hz,decide_eq_true_eq,decide_eq_true_eq,h]
    exact (Classical.em _).symm

private theorem miss_ok (hi : i < g.quota) (hj : j < 2) :
    Holds x.env (g.miss i j) := by
  have h : g.slot i j < 720 := (x.valid.check ⟨i,hi⟩ ⟨j,hj⟩).1
  rw [miss,holds_union,holds_neg,holds_neg,x.at_loss hi,
    x.at_bit (⟨by decide,by decide⟩ : Active 2) (by simp [width];omega),
    decide_eq_false_iff_not,decide_eq_false_iff_not,heap,← Nat.add_assoc]
  unfold hit
  rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;> omega

private theorem report (hi : i < n) (h : x.env (loss i) = true) : Holds x.env (anyLoss n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [anyLoss,holds_union,holds_pos]
    by_cases e : i=n
    · exact .inr (by rwa [← e])
    exact .inl (ih (by omega))

private theorem missing : Holds x.env (anyLoss g.quota) := by
  apply Classical.byContradiction
  intro none
  apply x.fails
  intro i hi
  by_cases h : x.hit i 0 = 0
  · exact ⟨0,by decide,h⟩
  by_cases h' : x.hit i 1 = 0
  · exact ⟨1,by decide,h'⟩
  exact False.elim (none (x.report hi (by rw [x.at_loss hi,decide_eq_true_eq];exact ⟨h,h'⟩)))

theorem models (r : Nat) : Holds x.env (g.input r) := by
  unfold input part
  split
  · exact x.play_ok _ _ _
  split
  · exact x.expect_ok (by omega)
  split
  · exact x.miss_ok (by omega) (by omega)
  exact x.missing

end Failure

variable {g : Plan} {B a : Nat}

private theorem count_list (u v a n : Nat) :
    count u v a n =
      ((List.range n).filter fun i => decide (value u v (a+i) = 0)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold count at ih ⊢
    rw [total_add _ a n 1,List.range_succ,List.filter_append,List.length_append,ih]
    simp only [total,Nat.add_zero,mark,List.filter_cons,List.filter_nil]
    by_cases h : value u v (a+n) = 0 <;> simp [h]

theorem Covered.lower (hv : g.Valid) (hc : g.Covered a) :
    g.quota ≤ count g.u g.v a 720 := by
  let pick := fun i => if value g.u g.v (a+g.slot i 0) = 0 then 0 else 1
  let pos := fun i => g.slot i (pick i)
  have hx (i : Nat) (hi : i < g.quota) : pos i < 720 ∧ g.owner (pos i) = i :=
    hv.check ⟨i,hi⟩ ⟨pick i,by unfold pick;split <;> decide⟩
  have hz (i : Nat) (hi : i < g.quota) : value g.u g.v (a+pos i) = 0 := by
    unfold pos pick
    obtain ⟨j,hj,ht⟩ := hc _ hi
    rcases (by omega : j=0 ∨ j=1) with rfl|rfl <;> split <;> omega
  let hits := (List.range 720).filter fun i => decide (value g.u g.v (a+i) = 0)
  let chosen := (List.range g.quota).map pos
  have nd : chosen.Nodup := by
    unfold chosen
    rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
    intro i j hi hj hl
    simp only [List.length_map,List.length_range] at hi hj
    simp only [List.getElem_map,List.getElem_range]
    intro he
    have ht := congrArg g.owner he
    rw [(hx i hi).2,(hx j hj).2] at ht
    omega
  have sub : chosen ⊆ hits := by
    intro i hi
    obtain ⟨z,hz',rfl⟩ := List.mem_map.mp hi
    have hl := List.mem_range.mp hz'
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hx z hl).1,decide_eq_true (hz z hl)⟩
  rw [count_list]
  simpa only [chosen,List.length_map,List.length_range] using nd.length_le_of_subset sub

def Checked (g : Plan) : Prop := ∀ {f}, (∀ i, Holds f (g.input i)) → False

theorem local_lower (hv : g.Valid) (hc : g.Checked) (hb : 288 ∣ B)
    (ht : ∀ i, i < 62 → Piece g.u (value g.u g.v) (B+1260+30*i)) :
    g.quota ≤ count g.u g.v (B/2+720) 720 := by
  apply Covered.lower hv
  apply Classical.byContradiction
  intro he
  let x : Failure g := ⟨hv,B,hb,ht,he⟩
  exact hc x.models

end IMark.Long.HalfTiles.Plan
