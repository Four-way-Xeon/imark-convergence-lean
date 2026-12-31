import IMark.Research.Transfer14CoverBook
import IMark.Research.Tracks

/-!
# A finite obstruction to constant central progressions

Each centre is 30·n times a divisor of 432. If the central progression
does not change near any of the twenty centres, one of the twelve
interior triangles must have either three nonzeros or two zero parents.
-/

namespace IMark.Long.Rank.Phase14.Cover

open Transfer.Check IMark.Long.Tracks

variable {n r t k : Nat}

def scale (r : Nat) := 2^(r/4) * 3^(r%4)
def origin (n r : Nat) := 30*(scale r*n)
def Zero (x : Nat) := value 1 4 x = 0

def Constant (n r k : Nat) : Prop :=
  ∀ x, origin n r ≤ x+30 → x ≤ origin n r+5*k → 5 ∣ x →
    (Zero x ↔ Zero (origin n r))

theorem scale_pos (r : Nat) : 0 < scale r :=
  Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))

theorem scale_dvd (hr : r < 20) : scale r ∣ 432 := by
  have h : ∀ r : Fin 20, scale r.val ∣ 432 := by decide +kernel
  exact h ⟨r,hr⟩

theorem origin_large (hn : 2 ≤ n) (r : Nat) : 60 ≤ origin n r := by
  have := Nat.le_mul_of_pos_left n (scale_pos r)
  unfold origin
  omega

theorem origin_half (n : Nat) (hr : r < 20) (hp : 4 ≤ r) :
    2*origin n (r-4) = origin n r := by
  have h : ∀ r : Fin 20, 4 ≤ r.val → 2*scale (r.val-4) = scale r.val := by decide +kernel
  have he : 2*scale (r-4) = scale r := h ⟨r,hr⟩ hp
  unfold origin
  rw [Nat.mul_left_comm 2 30, ← Nat.mul_assoc 2,he]

theorem origin_third (n : Nat) (hr : r < 20) (hp : r%4 ≠ 0) :
    3*origin n (r-1) = origin n r := by
  have h : ∀ r : Fin 20, r.val%4 ≠ 0 → 3*scale (r.val-1) = scale r.val := by decide +kernel
  have he : 3*scale (r-1) = scale r := h ⟨r,hr⟩ hp
  unfold origin
  rw [Nat.mul_left_comm 3 30, ← Nat.mul_assoc 3,he]

private def heap (n r t : Nat) := origin n r + t - 30

private def env (n v : Nat) :=
  decide (value 1 4 (heap n ((v-1)/1024) ((v-1)%1024)) = 0)

private theorem val_hit (n r : Nat) (ht : t < 1024) :
    Holds (env n) (hit r t) ↔ Zero (heap n r t) := by
  rw [hit,holds_pos,env,decide_eq_true_eq,atom,
    show (1+r*1024+t-1)/1024 = r by omega,show (1+r*1024+t-1)%1024 = t by omega]
  rfl

private theorem val_miss (n r : Nat) (ht : t < 1024) :
    Holds (env n) (miss r t) ↔ ¬ Zero (heap n r t) := by
  rw [miss,holds_neg,env,decide_eq_false_iff_not,atom,
    show (1+r*1024+t-1)/1024 = r by omega,show (1+r*1024+t-1)%1024 = t by omega]
  rfl

private theorem half (n : Nat) (hr : r < 20) (hp : 4 ≤ r) :
    heap n (r-4) (15+t/2) = heap n r t/2 := by
  have := origin_half n hr hp
  unfold heap
  omega

private theorem third (n : Nat) (hr : r < 20) (hp : r%4 ≠ 0) :
    heap n (r-1) (20+t/3) = heap n r t/3 := by
  have := origin_third n hr hp
  unfold heap
  omega

private theorem must_ok (hn : 2 ≤ n) (hr : r < 20) (ht : 4 ≤ t) (hu : t ≤ 430) :
    Holds (env n) (must r t) := by
  have := origin_large hn r
  unfold must
  dsimp only
  rw [holds_union, holds_union, holds_union, holds_union,
    val_hit n _ (by omega),val_hit n _ (by omega),val_hit n _ (by omega)]
  by_cases h : Zero (heap n r t)
  · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
  by_cases h₁ : Zero (heap n r (t-1))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h₁)))
  by_cases h₄ : Zero (heap n r (t-4))
  · exact Or.inl (Or.inl (Or.inr h₄))
  have hm := gate_of_ne (by decide : 0 < 1) (by decide : 1 < 4)
    (by unfold heap; omega) h
    (by rwa [show heap n r t-4 = heap n r (t-4) by unfold heap; omega])
    (by rwa [show heap n r t-1 = heap n r (t-1) by unfold heap; omega])
  rcases gate_cases hm with ⟨hd,hz⟩|⟨hd,hz⟩
  · apply Or.inl
    apply Or.inr
    rw [ite_eq_left (show 2 ∣ t by unfold heap origin at hd; unfold origin at this; omega)]
    split
    · rw [val_hit _ _ (by omega),half _ hr (by assumption)]
      exact hz
    · exact holds_top
  · apply Or.inr
    rw [ite_eq_left (show 3 ∣ t by unfold heap origin at hd; unfold origin at this; omega)]
    split
    · rw [val_hit _ _ (by omega),third _ hr (by assumption)]
      exact hz
    · exact holds_top

private theorem cell_ok (hn : 2 ≤ n) (hr : r < 20) (ht : 4 ≤ t) (hu : t ≤ 430) (j : Nat) :
    Holds (env n) (cell r t j) := by
  have := origin_large hn r
  unfold cell
  split
  · exact must_ok hn hr ht hu
  by_cases h : Zero (heap n r t)
  · split
    · rw [holds_union,val_miss _ _ (by omega),val_miss _ _ (by omega)]
      apply Or.inr
      rw [show heap n r (t-1) = heap n r t-1 by unfold heap; omega]
      exact sub_u_ne (by decide) (by unfold heap; omega) h
    split
    · rw [holds_union,val_miss _ _ (by omega),val_miss _ _ (by omega)]
      apply Or.inr
      rw [show heap n r (t-4) = heap n r t-4 by unfold heap; omega]
      exact sub_v_ne (by decide) (by unfold heap; omega) h
    split
    · rename_i he
      rw [holds_union,val_miss _ _ (by omega),val_miss _ _ (by omega),half _ hr he.2.2]
      have ht' := he.2.1
      have hd : 2 ∣ heap n r t := by unfold heap origin; omega
      apply Or.inr
      exact quotient_ne (Or.inl rfl) (by unfold heap; omega) (by rwa [Nat.mul_div_cancel' hd])
    split
    · rename_i he
      rw [holds_union,val_miss _ _ (by omega),val_miss _ _ (by omega),third _ hr he.2.2]
      have ht' := he.2.1
      have hd : 3 ∣ heap n r t := by unfold heap origin; omega
      apply Or.inr
      exact quotient_ne (Or.inr rfl) (by unfold heap; omega) (by rwa [Nat.mul_div_cancel' hd])
    · exact holds_top
  · repeat' split
    all_goals first | exact holds_top | exact holds_union.mpr (Or.inl ((val_miss n r (by omega)).mpr h))

private theorem part_ok (hn : 2 ≤ n) (hk : 80 ≤ k)
    (h : ∀ r, r < 20 → Constant n r k)
    (each : ∀ r, r < 20 → inner r → Zero (origin n r) ∨
      Zero (origin n (r-4)) ∨ Zero (origin n (r-1)))
    (few : ∀ r, r < 20 → inner r → ¬ (Zero (origin n (r-4)) ∧ Zero (origin n (r-1))))
    (r t j : Nat) : Holds (env n) (part r t j) := by
  unfold part
  split
  · rename_i he
    obtain ⟨hr,ht⟩ := he
    have hm : heap n r 30 = origin n r := by simp [heap]
    have h₀ (hd : 5 ∣ t) : Zero (heap n r t) ↔ Zero (origin n r) :=
      h r hr _ (by unfold heap; omega) (by unfold heap; omega) (by unfold heap origin; omega)
    split
    · exact cell_ok hn hr (by omega) ht _
    split
    · rename_i hf
      rw [holds_union,val_miss _ _ (by omega),val_hit _ _ (by decide),hm]
      have := h₀ hf.2
      grind
    split
    · rename_i hf
      rw [holds_union,val_hit _ _ (by omega),val_miss _ _ (by decide),hm]
      have := h₀ hf.2
      grind
    split
    · rename_i hf
      rw [holds_union,holds_union,val_hit _ _ (by decide),val_hit _ _ (by decide),
        val_hit _ _ (by decide)]
      simpa only [heap,Nat.add_sub_cancel,or_assoc] using each r hr hf.2
    split
    · rename_i hf
      rw [holds_union,val_miss _ _ (by decide),val_miss _ _ (by decide)]
      have hv := few r hr hf.2
      simp only [heap,Nat.add_sub_cancel]
      grind
    · exact holds_top
  · exact holds_top

theorem triangle (hn : 2 ≤ n) (hk : 80 ≤ k) (h : ∀ r, r < 20 → Constant n r k) :
    ∃ r, r < 20 ∧ inner r ∧
      ((¬ Zero (origin n r) ∧ ¬ Zero (origin n (r-4)) ∧ ¬ Zero (origin n (r-1))) ∨
       (Zero (origin n (r-4)) ∧ Zero (origin n (r-1)))) := by
  apply Classical.byContradiction
  intro no
  apply impossible (f := env n)
  intro u
  apply part_ok hn hk h
  · intro r hr hi
    apply Classical.byContradiction
    intro e
    exact no ⟨r,hr,hi,Or.inl ⟨fun he => e (.inl he),fun he => e (.inr (.inl he)),
      fun he => e (.inr (.inr he))⟩⟩
  · intro r hr hi he
    exact no ⟨r,hr,hi,.inr he⟩

end IMark.Long.Rank.Phase14.Cover
