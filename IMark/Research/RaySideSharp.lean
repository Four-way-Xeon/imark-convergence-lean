import IMark.Research.RaySideSupport

/-!
# Exact full-word state growth in the first starred game

The entire Sprague–Grundy word, not just its sampled centres, has
the same sharp growth exponent if pointwise convergence fails.
The second game's matching upper bound remains a centre result.
-/

namespace IMark.Long.OffsetGrid.StateCost

open Rank WeightBase

variable {b c : Nat}

theorem first_values (fail : ¬Pointwise 1 4) (hb : 1 < b)
    (parts : Split b c) (a : Admits b c) : PrefixOrder (value 1 4) b c 1 2 :=
  (first_sparse fail).sharp hb parts a (by decide)

theorem first_all (fail : ¬Pointwise 1 4) (hb : 1 < b) :
    ∃ c, Split b c ∧ Admits b c ∧ PrefixOrder (value 1 4) b c 1 2 := by
  obtain ⟨c,parts,a⟩ := decompose (by omega : 0 < b)
  exact ⟨c,parts,a,first_values fail hb parts a⟩

end IMark.Long.OffsetGrid.StateCost

namespace IMark.Long.PlusSeven14

open Rank.Phase14.Tail

def onset (N : Nat) := 1404000*(5*max 15552 (432*(6*N+9))+200)

/-- An explicit onset for the constant-one tail from a finite failed search. -/
theorem after_gap_explicit (N : Nat)
    (gap : ∀ k, N ≤ k → k ≤ last N → value 1 4 (30*k+7) ≠ 0) :
    ∀ n, onset N ≤ n → value 1 4 (5*n+2)=1 := by
  let A := max 15552 (432*(6*N+9))
  have start : 15552 ≤ A := by unfold A;omega
  have wide : 432*(6*N+9) ≤ A := by unfold A;omega
  have no : ∀ x, 5*A ≤ x → 5 ∣ x → value 1 4 x ≠ 0 := by
    intro y lo dv z
    obtain ⟨x,l,h,⟨r,rfl⟩,zero⟩ := (Predecessor.window14 (5*A)).mp ⟨y,lo,dv,z⟩
    obtain ⟨j,_,_,small,d,u,⟨m,rfl⟩,p⟩ := Train.six_short14 (by omega) zero
    have pos : 0 < Train.scale j := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have := Nat.div_le_div_left (a := r) small pos
    have := Nat.div_le_self r (Train.scale j)
    have c : Centre m := by
      unfold Centre Z
      rwa [show 30*m=5*(6*m) by omega]
    change _ ≤ max 669 (108*(5*A-1)+525) at h
    have endpoint : last N=108*A+93 := rfl
    rcases alternatives_at c with q|q|q|⟨_,q⟩ <;> exact gap _ (by omega) (by omega) q
  exact fun _ hn => explicit_one (5*A) no hn

end IMark.Long.PlusSeven14
