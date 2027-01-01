import IMark.Research.Edge23Model
import IMark.Research.Sparse

/-!
# A one-sided recurrence after a high projection weight

Write W(n) for the weight of n−5. No future weights or outcomes are
assumed. When W(n) ≥ 36, a losing centre must be divisible by twelve.
At an aligned centre the three entries just to its left are determined
by two left neighbours of exact quotients. The centre itself is then
given by a two-input recurrence when both neighbours are losing.
-/

namespace IMark.Long.Edge23

open Tracks OffsetGrid

variable {n k : Nat}

private def bits := 0x318c6230c6188c6318c62188c6230c631862188631886318c6218862188c62318863118620c61886231886230c631862308c6118c31886230c606318c6230863

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem small_cover :
    ∀ x : Fin 512, ∃ v : Fin 5, ∃ t : Fin 16,
      1 ≤ v.val ∧ t.val*5 ≤ x.val ∧ v.val ∣ x.val-t.val*5 ∧
      bits.testBit ((x.val-t.val*5)/v.val) = true := by
  decide +kernel

/-- Every short endpoint has an explicit low-cost projected zero. -/
theorem large (hw : 36 ≤ W n) : 512 ≤ n := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨⟨v,hv⟩,⟨t,ht⟩,pos,le,dv,hit⟩ := small_cover ⟨n-5,by omega⟩
  dsimp only at pos le dv hit
  have book := Sparse.base_sound (u := 2) (v := 3) (n := 512) (x := bits)
    (by decide) (by decide) (by decide +kernel)
  have z : Z ((n-5-t*5)/v) := by
    have low := Nat.div_le_self (n-5-t*5) v
    simpa using (book _ (by change (n-5-t*5)/v < 512; omega)).mp hit
  have f : Factor v := by
    rcases (by omega : v=1 ∨ v=2 ∨ v=3 ∨ v=4) with rfl|rfl|rfl|rfl
    · exact .one
    · exact Factor.one.two
    · exact Factor.one.three
    exact Factor.one.two.two
  have upper := factor_bound (n := n-5) (t := t) (by decide) (by decide) rfl z f
    (by rw [Nat.mul_div_cancel' dv];omega)
  unfold W at hw
  omega

private theorem no_fault (hw : 36 ≤ W n) (bad : Fault n k) : False :=
  Witness.absurd ⟨n,large hw,hw,k,bad⟩

def L (n : Nat) := Z (n-1)

private theorem top (n t : Nat) : Hit n 0 0 t ↔ Z (n-t) := by simp [Hit,d]

private theorem halfL (hn : 6 ∣ n) : Hit n 1 0 2 ↔ L (n/2) := by
  change 2 ∣ n-2 ∧ Z ((n-2)/2) ↔ Z (n/2-1)
  rw [show (n-2)/2 = n/2-1 by omega]
  exact and_iff_right (by omega)

private theorem thirdL (hn : 6 ∣ n) : Hit n 0 1 3 ↔ L (n/3) := by
  change 3 ∣ n-3 ∧ Z ((n-3)/3) ↔ Z (n/3-1)
  rw [show (n-3)/3 = n/3-1 by omega]
  exact and_iff_right (by omega)

/-- In particular neither an odd heap nor twice an odd heap can
terminate an arbitrarily heavy stretch. -/
theorem multiple (hw : 36 ≤ W n) (z : Z n) : 12 ∣ n := by
  apply Classical.byContradiction
  intro off
  exact no_fault hw (.lost ((top n 0).mpr z) off)

/-- The case n ≡ 2 modulo three is deliberately left open here.
For a pair of left neighbours this one exclusion is enough. -/
theorem residue (hw : 36 ≤ W n) (he : 2 ∣ n) (hl : L n) : n%3 ≠ 1 :=
  fun r => no_fault hw (.residue he r ((top n 1).mpr hl))

theorem two (hw : 36 ≤ W n) (hn : 6 ∣ n) : Z (n-2) ↔ ¬L (n/2) := by
  have := large hw
  constructor
  · intro z
    exact quotient_ne (.inl rfl) (by omega : 0 < n/2-1)
      (by rwa [show 2*(n/2-1) = n-2 by omega] : Z (2*(n/2-1)))
  intro h
  apply Classical.byContradiction
  intro miss
  exact no_fault hw (.two hn (fun x => miss ((top n 2).mp x)) (fun x => h ((halfL hn).mp x)))

theorem three (hw : 36 ≤ W n) (hn : 6 ∣ n) : Z (n-3) ↔ ¬L (n/3) := by
  have := large hw
  constructor
  · intro z
    exact quotient_ne (.inr rfl) (by omega : 0 < n/3-1)
      (by rwa [show 3*(n/3-1) = n-3 by omega] : Z (3*(n/3-1)))
  intro h
  apply Classical.byContradiction
  intro miss
  exact no_fault hw (.three hn (fun x => miss ((top n 3).mp x)) (fun x => h ((thirdL hn).mp x)))

theorem left (hw : 36 ≤ W n) (hn : 6 ∣ n) : L n ↔ L (n/3) := by
  constructor
  · intro z
    apply Classical.byContradiction
    intro h
    apply sub_u_ne (by decide) (by have := large hw;omega) z
    rw [show n-1-2 = n-3 by omega]
    exact (three hw hn).mpr h
  intro h
  apply Classical.byContradiction
  intro miss
  exact no_fault hw (.left hn (fun x => miss ((top n 1).mp x)) ((thirdL hn).mpr h))

/-- The left-neighbour pair lives on the two rows n and n/2. -/
structure Pair (n : Nat) : Prop where
  even : 4 ∣ n
  first : L n
  second : L (n/2)

theorem centre (hw : 36 ≤ W n) : Z n ↔ Pair n ∧ 3 ∣ n ∧ ¬Z (n/2) ∧ ¬Z (n/3) := by
  have sz := large hw
  constructor
  · intro z
    have m := multiple hw z
    have dv : 6 ∣ n := by omega
    refine ⟨⟨by omega,(left hw dv).mpr ?_,?_⟩,by omega,?_,?_⟩
    · apply Classical.byContradiction
      intro h
      exact sub_v_ne (by decide) (by omega) z ((three hw dv).mpr h)
    · apply Classical.byContradiction
      intro h
      exact sub_u_ne (by decide) (by omega) z ((two hw dv).mpr h)
    · exact quotient_ne (.inl rfl) (by omega : 0 < n/2)
        (by rwa [show 2*(n/2) = n by omega] : Z (2*(n/2)))
    exact quotient_ne (.inr rfl) (by omega : 0 < n/3)
      (by rwa [show 3*(n/3) = n by omega] : Z (3*(n/3)))
  rintro ⟨pair,m,a,b⟩
  have dv : 6 ∣ n := by have := pair.even; omega
  apply (real_zero_iff (by decide) (by decide) (by omega)).mpr
  refine ⟨fun e => (three hw dv).mp e ((left hw dv).mp pair.first),
    fun e => (two hw dv).mp e pair.second,?_⟩
  intro gate
  rcases gate_cases gate with ⟨_,h⟩|⟨_,h⟩
  · exact a h
  exact b h

end IMark.Long.Edge23
