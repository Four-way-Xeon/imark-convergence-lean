import IMark.Research.PlusSeven14Test
import IMark.Research.SparseGenerate

/-!
# Every nonempty subset of the four alternatives can occur

The table is verified on the actual game starting from heap zero.
In particular none of the four alternatives can be removed.
-/

namespace IMark.Long.PlusSeven14

def Occurs (a b c d : Bool) : Prop :=
  ∃ m, 0 < m ∧ Centre m ∧ (Hit m ↔ a) ∧ (Hit (2*m) ↔ b) ∧
    (Hit (3*m) ↔ c) ∧ (Hit (6*m+1) ↔ d)

private def rows : List Sparse.Line :=
  (sparse% 1 4 from 378000 length 180 seeds 0,0).1

private def atRow (x : Nat) :=
  if x < 49152 then 4 else if x = 63007 then 3 else if x = 94507 then 2 else 0

private def checked (x : Nat) (b : Bool) :=
  let w := Sparse.get rows (atRow x)
  decide (w.start ≤ x ∧ x-w.start < w.size ∧ w.bits.testBit (x-w.start) = b)

private theorem read {x : Nat} {b : Bool} (h : checked x b) : Z x ↔ b := by
  have known := Sparse.checked_sound (u := 1) (v := 4) (ls := rows)
    (by decide) (by decide) (by decide +kernel) (atRow x)
  unfold checked at h
  obtain ⟨l,r,e⟩ := of_decide_eq_true h
  have p := known _ r
  rw [Nat.add_sub_cancel' l,e] at p
  exact p.symm

private def sample (a b c d : Bool) : Nat :=
  [0,8,231,167,5,178,28,20,1050,1,36,7,39,11,37,26][
    8*a.toNat+4*b.toNat+2*c.toNat+d.toNat]?.getD 0

private theorem tested :
    ∀ a b c d : Bool, a ∨ b ∨ c ∨ d →
      let m := sample a b c d
      0 < m ∧ checked (30*m) true ∧ checked (30*m+7) a ∧
        checked (30*(2*m)+7) b ∧ checked (30*(3*m)+7) c ∧
        checked (30*(6*m+1)+7) d := by decide +kernel

theorem exact_table (a b c d : Bool) : Occurs a b c d ↔ a ∨ b ∨ c ∨ d := by
  constructor
  · rintro ⟨m,_,z,ha,hb,hc,hd⟩
    rw [← ha,← hb,← hc,← hd]
    rcases alternatives_at z with p|p|p|⟨_,p⟩
    · exact .inl p
    · exact .inr (.inl p)
    · exact .inr (.inr (.inl p))
    · exact .inr (.inr (.inr p))
  · intro h
    obtain ⟨l,z,ha,hb,hc,hd⟩ := tested a b c d h
    exact ⟨sample a b c d,l,(read z).mpr rfl,read ha,read hb,read hc,read hd⟩

end IMark.Long.PlusSeven14
