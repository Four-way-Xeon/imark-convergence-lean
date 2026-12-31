import IMark.Research.Transfer14FrontBridge
import IMark.Research.Transfer14FrontFixed
import IMark.Research.Transfer14FrontFixedClause

/-!
# Soundness of the additional clock premises

Changing the block index by 108 changes the numerator of the row
centre by a multiple of 216 d whenever the extra clock premise is
enabled. Integer division by 216 thus preserves the residue modulo d.
-/

namespace IMark.Long.Front.Local

open Rank.Transfer.Check

namespace Witness

variable {g : Config} (x : Witness g)

private theorem prescribed {r d : Nat} (h : 216*d ∣ 108*factor r) :
    x.center r % d = (x.n%108 * factor r / 216)%d := by
  obtain ⟨m,hm⟩ := h
  have e : factor r*x.n = x.n%108*factor r + 216*(d*(m*(x.n/108))) := by
    calc
      _ = (x.n%108+108*(x.n/108))*factor r := by rw [Nat.mod_add_div,Nat.mul_comm]
      _ = _ := by rw [Nat.add_mul, Nat.mul_right_comm 108 _ (factor r),hm]
                  simp only [Nat.mul_assoc]
  rw [center,e,Nat.add_mul_div_left _ _ (by decide : 0 < 216),Nat.add_mul_mod_self_left]

theorem fixed_pick_ok (hp : g.Extra (x.root-30)) (hq : g.Extra (x.root+30))
    (hf : x.n%108 = ((x.root%30+2)/5+5)%6+1) (i j : Nat) :
    Holds x.env (FixedTest.pick g i j) := by
  unfold FixedTest.pick
  split
  · exact x.pick_ok _ _ (fun _ => False.elim (by omega))
  by_cases hi : x.id = i
  · subst i
    rw [x.id_info.2.2]
    split
    · rw [holds_union,holds_pos,x.val_p (by decide) (by unfold rootCol; omega),trueBit,
        x.root_heap 30,decide_eq_true_eq]
      exact .inr hq.2
    split
    · have he : x.heap 24 (rootCol (x.root%30)-30) = x.root-30 := by
        rw [heap,x.root_center,rootCol,n]
        have := x.high
        omega
      rw [holds_union,holds_pos,x.val_p (by decide) (by unfold rootCol; omega),trueBit,
        he,decide_eq_true_eq]
      exact .inr hp.2
    dsimp only
    split
    · rename_i h
      rw [holds_union,holds_pos,x.val_clk h.1 (by omega) (Nat.mod_lt _ (by omega)),
        decide_eq_true_eq,x.prescribed h.2,hf]
      exact .inr rfl
    · exact holds_top
  · have hm : Holds x.env (neg (mode i)) := by
      rw [holds_neg,x.val_mode,decide_eq_false_iff_not]
      exact hi
    dsimp only
    repeat' split
    all_goals first | exact holds_top | exact holds_union.mpr (.inl hm)

theorem fixed_model (hp : g.Extra (x.root-30)) (hq : g.Extra (x.root+30))
    (hf : x.n%108 = ((x.root%30+2)/5+5)%6+1) (u : Nat) :
    Holds x.env (FixedTest.input g u) := by
  unfold FixedTest.input FixedTest.part
  split
  · exact x.fixed_pick_ok hp hq hf _ _
  · exact x.part_ok _ _ _ (fun _ => False.elim (by omega))

end Witness

theorem fixed_of_book {g : Config} (hu : 0 < g.u) (hv : g.u < g.v) (hl : g.v ≤ 4)
    (book : ∀ {f : Env}, (∀ i, Holds f (FixedTest.input g i)) → False) : g.Fixed := by
  intro x i hx hi hp hq hf
  apply Classical.byContradiction
  intro no
  let w : Witness g := ⟨hl,hu,hv,x,i,hx,hi,no⟩
  exact book (w.fixed_model hp hq hf)

end IMark.Long.Front.Local
