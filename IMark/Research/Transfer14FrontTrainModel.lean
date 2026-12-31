import IMark.Research.Transfer14FrontTrainClause
import IMark.Research.Tracks

/-!
# Interpreting the quotient rows in the true game

The base X = 5n+255 is at least 511. All inspected offsets precede
it by at most 510. No truncation at zero is needed in an active
subtraction clause.
-/

namespace IMark.Long.Train

open Rank.Transfer.Check

def Double (u v m : Nat) : Prop :=
  value u v (5*m) = 0 ∧ value u v (5*(m+1)) = 0

def Nearby (u v n : Nat) : Prop :=
  ∃ d m, d ∈ [1,2,3,4,6] ∧ m ≤ n/d+4 ∧ n/d ≤ m+4 ∧ Double u v m

structure Model where
  u : Nat
  v : Nat
  n : Nat
  hu : 0 < u
  hv : u < v
  large : 52 ≤ n
  root : value u v (5*n) = 0
  isolated : ¬ Nearby u v n

namespace Model

variable (x : Model) {r i j d b t m : Nat}

def X := 5*x.n+255

def hit (d i : Nat) : Prop := d ∣ x.X-i ∧ value x.u x.v ((x.X-i)/d) = 0

instance (d i : Nat) : Decidable (x.hit d i) := by unfold hit; infer_instance

def env (a : Nat) : Bool :=
  let r := (a-1)/512
  let i := (a-1)%512
  if r < 25 then decide (x.hit (scale r) i)
  else decide (x.X % scale (r-25) = i)

private theorem high : 511 ≤ x.X := by have := x.large; unfold X; omega

private theorem env_p (hr : r < 25) (hi : i < 512) :
    x.env (p r i) = decide (x.hit (scale r) i) := by
  have a : (p r i-1)/512 = r := by unfold p; omega
  have b : (p r i-1)%512 = i := by unfold p; omega
  simp only [env,a,b,ite_eq_left hr]

private theorem pos_scale (r : Nat) : 0 < scale r :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

private theorem twice (r : Nat) : scale (r+5) = 2*scale r := by
  unfold scale
  rw [show (r+5)/5 = r/5+1 by omega, show (r+5)%5 = r%5 by omega, Nat.pow_succ]
  ac_rfl

private theorem triple (hr : r%5 < 4) : scale (r+1) = 3*scale r := by
  unfold scale
  rw [show (r+1)/5 = r/5 by omega, show (r+1)%5 = r%5+1 by omega, Nat.pow_succ]
  ac_rfl

private theorem env_c (hr : scale r < 512) (i : Nat) :
    x.env (c r i) = decide (x.X%scale r = i%scale r) := by
  have hi := Nat.mod_lt i (pos_scale r)
  have a : (c r i-1)/512 = 25+r := by unfold c p; omega
  have b : (c r i-1)%512 = i%scale r := by unfold c p; omega
  simp only [env,a,b,ite_eq_right (by omega : ¬ 25+r < 25),Nat.add_sub_cancel_left]

private theorem down {y d e i : Nat} (h : d ∣ e) (hc : y%e = i%e) : y%d = i%d := by
  rw [← Nat.mod_mod_of_dvd y h,hc,Nat.mod_mod_of_dvd _ h]

private theorem lift_two {y : Nat} (hi : i < d) (he : y%d = i) :
    y%(2*d) = i ∨ y%(2*d) = i+d := by
  have h := Nat.mod_lt y (show 0 < 2*d by omega)
  have hr : y%(2*d)%d = i := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left d 2),he]
  by_cases e : y%(2*d) < d
  · left
    rwa [Nat.mod_eq_of_lt e] at hr
  · rw [Nat.mod_eq_sub_mod (by omega : y%(2*d) ≥ d), Nat.mod_eq_of_lt (by omega)] at hr
    omega

private theorem lift_three {y : Nat} (hi : i < d) (he : y%d = i) :
    y%(3*d) = i ∨ y%(3*d) = i+d ∨ y%(3*d) = i+2*d := by
  have h := Nat.mod_lt y (show 0 < 3*d by omega)
  have hr : y%(3*d)%d = i := by rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left d 3),he]
  by_cases e : y%(3*d) < d
  · left
    rwa [Nat.mod_eq_of_lt e] at hr
  rw [Nat.mod_eq_sub_mod (by omega : y%(3*d) ≥ d)] at hr
  by_cases e' : y%(3*d)-d < d
  · rw [Nat.mod_eq_of_lt e'] at hr
    omega
  rw [Nat.mod_eq_sub_mod (by omega : y%(3*d)-d ≥ d),Nat.mod_eq_of_lt (by omega)] at hr
  omega

private theorem clocks_ok (hd : scale r < 512) (hi : i < scale r) (j : Nat) :
    Holds x.env (clocks r i j) := by
  unfold clocks
  dsimp only
  split
  · split
    · rename_i h
      subst r
      rw [holds_pos,x.env_c hd,decide_eq_true_eq,show scale 0 = 1 by decide]
      omega
    · exact holds_top
  split
  · split
    · rename_i h
      have a := x.env_c h.2
      split
      · simp only [holds_union,holds_neg,holds_pos,x.env_c hd,a,twice,
          decide_eq_false_iff_not,decide_eq_true_eq,Nat.mod_eq_of_lt hi,
          Nat.mod_eq_of_lt (by omega : i < 2*scale r),
          Nat.mod_eq_of_lt (by omega : i+scale r < 2*scale r)]
        by_cases e : x.X%scale r = i
        · have := lift_two hi e
          omega
        · exact .inl (.inl e)
      · simp only [holds_union,holds_neg,a,twice,decide_eq_false_iff_not,
          Nat.mod_eq_of_lt (by omega : i < 2*scale r),
          Nat.mod_eq_of_lt (by omega : i+scale r < 2*scale r)]
        omega
    · exact holds_top
  split
  · split
    · rename_i h
      have a := x.env_c h.2.2
      split
      · simp only [holds_union,holds_neg,holds_pos,x.env_c hd,a,triple h.1,
          decide_eq_false_iff_not,decide_eq_true_eq,Nat.mod_eq_of_lt hi,
          Nat.mod_eq_of_lt (by omega : i < 3*scale r),
          Nat.mod_eq_of_lt (by omega : i+scale r < 3*scale r),
          Nat.mod_eq_of_lt (by omega : i+2*scale r < 3*scale r)]
        by_cases e : x.X%scale r = i
        · have := lift_three hi e
          omega
        · exact .inl (.inl (.inl e))
      · repeat' split
        all_goals
          simp only [holds_union,holds_neg,a,triple h.1,decide_eq_false_iff_not,
            Nat.mod_eq_of_lt (by omega : i < 3*scale r),
            Nat.mod_eq_of_lt (by omega : i+scale r < 3*scale r),
            Nat.mod_eq_of_lt (by omega : i+2*scale r < 3*scale r)] <;> omega
    · exact holds_top
  split
  · rename_i h
    have eq : scale r = 2*scale (r-5) := by rw [← twice,Nat.sub_add_cancel h.2]
    rw [holds_union,holds_neg,holds_pos,x.env_c hd,x.env_c (by omega),
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases he : x.X%scale r = i%scale r
    · exact .inr (down (by rw [eq]; exact Nat.dvd_mul_left _ _) he)
    · exact .inl he
  split
  · rename_i h
    have eq : scale r = 3*scale (r-1) := by
      rw [← triple (by omega : (r-1)%5 < 4), Nat.sub_add_cancel (by omega)]
    rw [holds_union,holds_neg,holds_pos,x.env_c hd,x.env_c (by omega),
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases he : x.X%scale r = i%scale r
    · exact .inr (down (by rw [eq]; exact Nat.dvd_mul_left _ _) he)
    · exact .inl he
  · exact holds_top

private theorem hit_rem (hi : i ≤ 510) (h : x.hit d i) : x.X%d = i%d := by
  obtain ⟨m,e⟩ := h.1
  have := x.high
  rw [show x.X = i + d*m by omega, Nat.add_mul_mod_self_left]

private theorem rule (hd : 0 < d) (hi : i+x.v*d ≤ 510) (hm : x.X%d = i%d) :
    x.hit d i ↔ ¬x.hit d (i+x.u*d) ∧ ¬x.hit d (i+x.v*d) ∧
      ¬x.hit (2*d) i ∧ ¬x.hit (3*d) i := by
  have div : d ∣ x.X-i := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq hm)
  have height := x.high
  obtain ⟨m,e⟩ := div
  have enough : x.v ≤ m := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_comm d x.v]; omega : d*x.v ≤ d*m) hd
  have shift (s : Nat) : x.hit d (i+s*d) ↔ value x.u x.v (m-s) = 0 := by
    have eq : x.X-(i+s*d) = d*(m-s) := by
      rw [← Nat.sub_sub,e,Nat.mul_sub,Nat.mul_comm s]
    unfold hit
    rw [eq,Nat.mul_div_cancel_left _ hd,and_iff_right (Nat.dvd_mul_right _ _)]
  have cut (b : Nat) : x.hit (b*d) i ↔ b ∣ m ∧ value x.u x.v (m/b) = 0 := by
    unfold hit
    rw [e,Nat.mul_comm b,Nat.mul_dvd_mul_iff_left hd,← Nat.div_div_eq_div_mul,
      Nat.mul_div_cancel_left _ hd]
  have gate : 0 ∈ divValues x.u x.v m ↔ x.hit (2*d) i ∨ x.hit (3*d) i := by
    rw [cut,cut]
    have mh : 0 < m := by have := x.hu; have := x.hv; omega
    constructor
    · exact Tracks.gate_cases
    · rintro (⟨he,hz⟩|⟨he,hz⟩)
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨2,by simp,by decide,mh,he,rfl⟩,hz⟩
      · exact List.mem_map.mpr ⟨_,mem_divisions.mpr ⟨3,by simp,by decide,mh,he,rfl⟩,hz⟩
  have main : x.hit d i ↔ value x.u x.v m = 0 := by
    unfold hit
    rw [e,Nat.mul_div_cancel_left _ hd,and_iff_right (Nat.dvd_mul_right _ _)]
  rw [main,Tracks.real_zero_iff x.hu x.hv enough,shift,shift]
  grind

private theorem play_ok (hr : r < 20) (hr' : r%5 < 4) (hd : scale r < 512)
    (hi : i+x.v*scale r ≤ 510) (j : Nat) : Holds x.env (play x.u x.v r i j) := by
  have hui := Nat.mul_le_mul_right (scale r) (Nat.le_of_lt x.hv)
  have hc := x.hit_rem (i := i) (d := scale r) (by omega)
  have hg := x.rule (pos_scale r) hi
  unfold play
  dsimp only
  repeat' split
  all_goals
    simp only [holds_union,holds_neg,holds_pos,x.env_c hd,
      x.env_p (by omega : r < 25) (by omega : i < 512),
      x.env_p (by omega : r < 25) (by omega : i+x.u*scale r < 512),
      x.env_p (by omega : r < 25) (by omega : i+x.v*scale r < 512),
      x.env_p (by omega : r+5 < 25) (by omega : i < 512),
      x.env_p (by omega : r+1 < 25) (by omega : i < 512),
      twice,triple hr',decide_eq_false_iff_not,decide_eq_true_eq] <;> grind

private theorem double_hit (hr : r < 25) (hd : scale r ≤ 6)
    (hi : i ≤ 510) (hl : 5*scale r ≤ i)
    (ha : i ≤ 255+20*scale r) (hb : 255 ≤ i+20*scale r) (hc : i%5 = 0)
    (h : x.hit (scale r) i) (h' : x.hit (scale r) (i-5*scale r)) : False := by
  have tab : ∀ k : Fin 25, scale k.val ≤ 6 →
      scale k.val = 1 ∨ scale k.val = 2 ∨ scale k.val = 3 ∨ scale k.val = 4 ∨ scale k.val = 6 :=
    by decide +kernel
  have rows := tab ⟨r,hr⟩ hd
  change scale r = 1 ∨ scale r = 2 ∨ scale r = 3 ∨ scale r = 4 ∨ scale r = 6 at rows
  generalize scale r = d at *
  apply x.isolated
  refine ⟨d,((x.X-i)/d)/5,?_,?_,?_,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact rows
  · have := x.high
    unfold X at *
    rcases rows with rfl|rfl|rfl|rfl|rfl <;> omega
  · have := x.high
    unfold X at *
    rcases rows with rfl|rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨hm,hz⟩ := h
    have hz' := h'.2
    have high := x.high
    have eq : 5*((x.X-i)/d/5) = (x.X-i)/d ∧
        5*((x.X-i)/d/5+1) = (x.X-(i-5*d))/d := by
      unfold X at *
      rcases rows with rfl|rfl|rfl|rfl|rfl <;> omega
    unfold Double
    rw [eq.1,eq.2]
    exact ⟨hz,hz'⟩

private theorem part_ok (r i j : Nat) : Holds x.env (part x.u x.v r i j) := by
  unfold part
  dsimp only
  split
  · rw [holds_pos,x.env_p (by decide) (by decide),decide_eq_true_eq,hit,
      show scale 0 = 1 by decide, X,Nat.add_sub_cancel,Nat.div_one]
    exact ⟨Nat.one_dvd _,x.root⟩
  split
  · exact holds_top
  rename_i h
  have hr : r < 25 := by omega
  have hd : scale r < 512 := by omega
  split
  · split
    · exact x.clocks_ok hd (by omega) _
    · exact holds_top
  split
  · exact holds_top
  rename_i he
  have hi : i ≤ 510 := by omega
  split
  · rw [holds_union,holds_neg,holds_pos,x.env_p hr (by omega),x.env_c hd,
      decide_eq_false_iff_not,decide_eq_true_eq]
    by_cases hz : x.hit (scale r) i
    · exact .inr (x.hit_rem hi hz)
    · exact .inl hz
  split
  · split
    · rename_i good
      obtain ⟨hd',hl,ha,hb,hc⟩ := good
      rw [holds_union,holds_neg,holds_neg,x.env_p hr (by omega),x.env_p hr (by omega),
        decide_eq_false_iff_not,decide_eq_false_iff_not]
      by_cases hz : x.hit (scale r) i
      · exact .inr (x.double_hit hr hd' hi hl ha hb hc hz)
      · exact .inl hz
    · exact holds_top
  split
  · exact x.play_ok (by omega) (by omega) hd (by omega) _
  · exact holds_top

theorem models (k : Nat) : Holds x.env (input x.u x.v k) := x.part_ok _ _ _

end Model
end IMark.Long.Train
