import IMark.Research.RaySixBook

/-!
# An optimal base-six automaton for the 3,15 outcome word

There are precisely 28 necessary states when the input is the canonical
representation of a positive heap. The 29th state in the transition table
is needed only for an empty prefix. Nine explicit suffixes distinguish
the 28 positive states.
-/

namespace IMark.Long.SixWaves.Digits

open Complexity RayAutomatic

private theorem actual (n : Nat) : value 3 15 n=0 ↔
    (3 ≤ n → value 3 15 (n-3) ≠ 0) ∧
    (15 ≤ n → value 3 15 (n-15) ≠ 0) ∧
    (0 < n → 2 ∣ n → value 3 15 (n/2) ≠ 0) ∧
    (0 < n → 3 ∣ n → value 3 15 (n/3) ≠ 0) := by
  rw [value_eq,mex_eq_zero_iff]
  by_cases a : 15 ≤ n <;> by_cases c : 3 ≤ n <;>
    simp [moves,IMark.moves,a,c,mem_divisions] <;> grind

theorem correct (n : Nat) : loss (state n)=true ↔ value 3 15 n=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have h := rule n
    unfold Rule at h
    rw [h,actual]
    refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
    · exact forall_congr' fun le => not_congr (ih (n-3) (by omega))
    · exact forall_congr' fun le => not_congr (ih (n-15) (by omega))
    · exact forall_congr' fun pos => forall_congr' fun _ => not_congr (ih (n/2) (by omega))
    exact forall_congr' fun pos => forall_congr' fun _ => not_congr (ih (n/3) (by omega))

private theorem valid : ∀ q : Fin 29, ∀ d : Fin 6, 0 < q.val+d.val →
    0 < tick q.val d.val ∧ tick q.val d.val ≤ 28 := by decide +kernel

theorem bounds (n : Nat) (hn : 0 < n) : 0 < state n ∧ state n ≤ 28 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [state,ite_eq_right (by omega)]
    have low : state (n/6) < 29 ∧ 0 < state (n/6)+n%6 := by
      by_cases little : n/6=0
      · rw [little,start];omega
      have := ih (n/6) (by omega) (by omega)
      omega
    exact valid ⟨_,low.1⟩ ⟨n%6,by omega⟩ low.2

private def idx (n : Nat) : Fin 28 :=
  if h : 0 < n then ⟨state n-1,by have := bounds n h;omega⟩ else 0

private theorem digit (n : Nat) (hn : 0 < n) : (idx n).val+1=state n := by
  rw [idx,dite_eq_left hn]
  exact Nat.sub_add_cancel (bounds n hn).1

private def delta28 (q : Fin 28) (d : Fin 6) : Fin 28 :=
  ⟨tick (q.val+1) d.val-1,by
    have h : 0 < tick (q.val+1) d.val ∧ tick (q.val+1) d.val ≤ 28 :=
      valid ⟨q.val+1,by omega⟩ d (by simp;omega)
    omega⟩

def machine : DigitMachine 6 28 (labels 3 15) where
  state := idx
  step := delta28
  read q := if loss (q.val+1) then 0 else 1
  update n hn d := by
    apply Fin.ext
    have left := digit (6*n+d.val) (by omega)
    rw [update n d.isLt] at left
    change (idx _).val=tick ((idx n).val+1) d.val-1
    rw [digit n hn]
    omega
  correct n hn := by
    rw [labels,digit n hn]
    simp only [correct]

theorem automatic : Automatic 6 (labels 3 15) := ⟨28,⟨machine⟩⟩

private def prefixAt (i : Nat) := ((0xab4e9519f3664b305cb13224078e1a3058a1220305080c101 : Nat) >>> (7*i))%128

private def endings : List (Nat × Nat) :=
  [(0,0),(1,0),(2,18),(1,3),(2,6),(2,12),(2,9),(2,27),(3,18)]

private theorem positive : ∀ i : Fin 28, 0 < prefixAt i.val := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 5000 in
private theorem distinct : ∀ i j : Fin 28, i.val < j.val → ∃ z ∈ endings,
    z.2 < 6^z.1 ∧ loss (state (6^z.1*prefixAt i.val+z.2)) ≠
      loss (state (6^z.1*prefixAt j.val+z.2)) := by
  decide +kernel

/-- Even allowing an arbitrary output alphabet does not reduce the
number of states needed to recognize the zero set on positive inputs. -/
theorem minimal {N : Nat} {f : Nat → Nat} (A : DigitMachine 6 N f)
    (reads : ∀ n, 0 < n → (f n=0 ↔ value 3 15 n=0)) : 28 ≤ N := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨i,j,lt,le,same⟩ := IMark.Gaps.collision (fun i => A.state (prefixAt i))
  obtain ⟨z,_,limit,ne⟩ := distinct ⟨i,by omega⟩ ⟨j,by omega⟩ lt
  have pi : 0 < prefixAt i := positive ⟨i,by omega⟩
  have pj : 0 < prefixAt j := positive ⟨j,by omega⟩
  have eq := A.aligned_blocks (by decide) pi pj same limit
  have p : 0 < 6^z.1 := Nat.pow_pos (by decide)
  apply ne
  apply Bool.eq_iff_iff.mpr
  change loss (state (6^z.1*prefixAt i+z.2)) = true ↔
    loss (state (6^z.1*prefixAt j+z.2)) = true
  rw [correct,correct,← reads _ (Nat.add_pos_left (Nat.mul_pos p pi) _),
    ← reads _ (Nat.add_pos_left (Nat.mul_pos p pj) _),eq]

end IMark.Long.SixWaves.Digits
