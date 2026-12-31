import IMark.Research.Transfer14FrontCells

/-!
# From a failed numerical step to a satisfying assignment

The new state v is chosen so that v+r/7 = u+3. This absorbs every
factor of two in the row scale. Multiplying the target heap by 2^v
therefore leaves a power of three times the old decorated heap,
up to a uniform additive error.
-/

namespace IMark.Long.Front.Local

open Rank.Transfer.Check

namespace Witness

variable {g : Config} (x : Witness g) {r i t s v : Nat}

theorem root_center : x.center 24 = x.n := by
  rw [center,show factor 24 = 216 by decide,Nat.mul_div_cancel_left _ (by decide)]

theorem id_info : x.id < 240 ∧ x.id/30 = x.state ∧ x.id%30 = x.root%30 := by
  have := x.valid.2.1
  unfold id
  omega

theorem root_heap (d : Nat) :
    x.heap 24 (rootCol (x.root%30)+d) = x.root+d := by
  rw [heap,x.root_center,rootCol,n]
  omega

private theorem raw (hr : r < 49) (hl : 9 ≤ t) (ht : t ≤ 93) :
    216*x.heap r t ≤ factor r*x.root + 104000 ∧
    factor r*x.root ≤ 216*x.heap r t + 104000 := by
  have hf : ∀ i : Fin 49, factor i.val ≤ 46656 := by decide +kernel
  have hcap : factor r ≤ 46656 := hf ⟨r,hr⟩
  have ha := Nat.mul_le_mul_left (factor r) (show x.root ≤ 5*x.n+2 by unfold n; omega)
  have hb := Nat.mul_le_mul_left (factor r) (show 5*x.n ≤ x.root+2 by unfold n; omega)
  rw [Nat.mul_add,Nat.mul_left_comm (factor r) 5] at ha hb
  unfold heap center
  omega

private theorem adjust (hr : r < 49) (hl : 9 ≤ t) (ht : t ≤ 93) (hv : v ≤ 7)
    (he : v+r/7 = x.state+3) :
    27*(2^v*x.heap r t) ≤ 3^(r%7)*(2^x.state*x.root)+2000000 ∧
    3^(r%7)*(2^x.state*x.root) ≤ 27*(2^v*x.heap r t)+2000000 := by
  have coeff : 2^v*factor r = 8*(3^(r%7)*2^x.state) := by
    rw [factor,← Nat.mul_assoc,← Nat.pow_add,he,Nat.pow_add]
    change 2^x.state * 8 * 3^(r%7) = _
    ac_rfl
  have cap : 2^v ≤ 128 := Nat.pow_le_pow_right (by decide : 0 < 2) hv
  obtain ⟨ha,hb⟩ := x.raw hr hl ht
  have h₁ := Nat.mul_le_mul_left (2^v) ha
  have h₂ := Nat.mul_le_mul_left (2^v) hb
  rw [Nat.mul_add, Nat.mul_left_comm (2^v) 216,← Nat.mul_assoc (2^v) (factor r),
    coeff, Nat.mul_assoc 8, Nat.mul_assoc (3^(r%7))] at h₁ h₂
  omega

private theorem forbid (hr : r < 49) (hi : i < 85) (_hs : s < 30)
    (hm : (x.heap r (9+i))%30 = s) (hz : x.trueBit r (9+i) = true) :
    allowed g r x.id s = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  unfold allowed at h
  simp only [decide_eq_true_eq,x.id_info.2.1,x.id_info.2.2] at h
  obtain ⟨h₀,hv,_,hu,hv',ht,hstep⟩ := h
  let v := next r x.state
  have he : v+r/7 = x.state+3 := by unfold v next; omega
  have err := x.adjust (v := v) (t := 9+i) hr (by omega) (by omega) hv he
  apply x.stuck
  refine ⟨x.heap r (9+i),v,r%7,?_,by omega,?_,err⟩
  · refine ⟨⟨?_,of_decide_eq_true hz⟩,hv,?_⟩
    · unfold Matching.Ideal
      omega
    · rwa [hm]
  · rwa [hm]

private theorem event_ok (hr : r < 49) (i s : Nat) : Holds x.env (event r i s) := by
  unfold event
  split
  · rename_i h
    obtain ⟨hi,hs,hd⟩ := h
    dsimp only
    rw [holds_union,holds_union,holds_union,holds_neg,holds_neg,holds_neg,holds_neg,
      x.val_clk hr (Or.inl rfl) (by omega), x.val_clk hr (Or.inr rfl) (by omega),
      x.val_p hr (by omega),x.val_ban hr (by omega),
      decide_eq_false_iff_not,decide_eq_false_iff_not]
    by_cases h₂ : x.center r % 2 = (s+103-i)/5%2
    · by_cases h₃ : x.center r % 3 = (s+103-i)/5%3
      · cases hp : x.trueBit r (9+i)
        · exact .inl (.inr rfl)
        apply Or.inr
        apply x.forbid hr hi hs _ hp
        have := x.height r
        unfold heap
        omega
      · exact .inl (.inl (.inr h₃))
    · exact .inl (.inl (.inl h₂))
  · exact holds_top

private theorem selected (i : Nat) : x.id < i → Holds x.env (disj i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    intro h
    rw [disj,holds_union,holds_pos,x.val_mode,decide_eq_true_eq]
    by_cases e : x.id = i
    · exact .inl e
    · exact .inr (ih (by omega))

theorem pick_ok (i j : Nat) (stop : 5 ≤ j → ¬g.Extra (x.root+30)) : Holds x.env (pick g i j) := by
  unfold pick
  split
  · exact x.selected _ x.id_info.1
  split
  · exact holds_top
  by_cases hi : x.id = i
  · subst i
    rw [x.id_info.2.1,x.id_info.2.2]
    split
    · rw [ite_eq_right (Nat.not_lt_of_ge x.valid.2.2)]
      exact holds_top
    split
    · rw [holds_union,holds_pos,x.val_p (by decide) (by unfold rootCol; omega),trueBit,
        show x.heap 24 (rootCol (x.root%30)) = x.root by simpa using x.root_heap 0,
        decide_eq_true_eq]
      exact .inr x.valid.1.2
    split
    · rw [holds_union,holds_pos,x.val_clk (by decide) (Or.inl rfl) (by omega),
        x.root_center,decide_eq_true_eq]
      exact .inr (by unfold n; omega)
    split
    · rw [holds_union,holds_pos,x.val_clk (by decide) (Or.inr rfl) (by omega),
        x.root_center,decide_eq_true_eq]
      exact .inr (by unfold n; omega)
    · rw [holds_union,holds_neg,holds_neg,x.val_p (by decide) (by unfold rootCol; omega),
        trueBit,x.root_heap 30,decide_eq_false_iff_not]
      apply Or.inr
      intro hp
      apply stop (by omega)
      have := x.valid.1.1
      unfold Matching.Ideal at this
      exact ⟨by unfold Matching.Ideal; omega,hp⟩
  · have hm : Holds x.env (neg (mode i)) := by
      rw [holds_neg,x.val_mode,decide_eq_false_iff_not]
      exact hi
    repeat' split
    all_goals first | exact holds_top | exact hm | exact holds_union.mpr (.inl hm)

private theorem select_ok (hr : r < 49) (i s : Nat) : Holds x.env (select g r i s) := by
  unfold select
  split
  · rename_i h
    have hs : s < 30 := by
      have hh := h.2
      simp only [allowed,decide_eq_true_eq] at hh
      exact hh.2.2.1
    rw [holds_union,holds_neg,holds_pos,x.val_mode,decide_eq_false_iff_not,
      x.val_ban hr (by omega)]
    by_cases he : x.id = i
    · exact .inr (he.symm ▸ h.2)
    · exact .inl he
  · exact holds_top

theorem part_ok (k i j : Nat) (control : k = 50 → Holds x.env (pick g i j)) : Holds x.env (part g k i j) := by
  unfold part
  split
  · exact x.row_ok (by omega) _ _
  split
  · exact x.clock_ok _ _
  split
  · exact control (by omega)
  split
  · exact x.event_ok (by omega) _ _
  split
  · exact x.select_ok (by omega) _ _
  · exact holds_top

theorem model (stop : ¬g.Extra (x.root+30)) (i : Nat) : Holds x.env (input g i) :=
  x.part_ok _ _ _ (fun _ => x.pick_ok _ _ (fun _ => stop))

end Witness

theorem jump_of_book {g : Config} (hu : 0 < g.u) (hv : g.u < g.v) (hl : g.v ≤ 4)
    (book : ∀ {f : Env}, (∀ i, Holds f (input g i)) → False) : g.Jump := by
  intro x i hx hi
  by_cases h : g.Extra (x+30)
  · exact .inl h
  apply Or.inr
  apply Classical.byContradiction
  intro no
  let w : Witness g := ⟨hl,hu,hv,x,i,hx,hi,no⟩
  exact book (w.model h)

end IMark.Long.Front.Local
