import IMark.Research.OddDichotomy
import IMark.Research.Sparse

/-!
# Explicit windows for the split-odd dichotomy

In each example Lean verifies all outcomes from heap zero through
the proposed window. The true zero just before that window certifies
the first possible endpoint. The displayed upper bounds need not
be optimal. Three more examples have the same sort of window, but
each violates a different arithmetic exclusion.
-/

namespace IMark.Long.OddPulse.Examples

variable {u v m x : Nat}

def LastEvenZero (u v m : Nat) : Prop :=
  2 ∣ m ∧ value u v m = 0 ∧ ∀ n, m < n → 2 ∣ n → value u v n ≠ 0

theorem LastEvenZero.lower (last : LastEvenZero u v m) (g : Split u v)
    {c : Nat} (hc : PaperBound u v c) : m+1 ≤ v+c := by
  by_cases h : v+c ≤ m
  · exact False.elim ((necessary g hc).2 m h last.1 last.2.1)
  omega

private theorem verify (g : Split u v) (even : 2 ∣ m)
    (ok : Sparse.baseOK u v (m+1+2*v) x = true) (hit : x.testBit m = true)
    (dry : ∀ j : Fin v, x.testBit (m+2+2*j.val) = false) :
    LastEvenZero u v m ∧ Dry u v (m+1) := by
  have base := Sparse.base_sound g.pos g.lt ok
  have bit (i : Nat) (hi : i < m+1+2*v) :
      x.testBit i = true ↔ value u v i = 0 := by
    simpa using base i hi
  have window : Dry u v (m+1) := by
    intro n lo hi e z
    let j : Fin v := ⟨(n-m-2)/2,by omega⟩
    have empty := dry j
    have eq : m+2+2*j.val = n := by unfold j; simp only; omega
    rw [eq,(bit n hi).mpr z] at empty
    contradiction
  exact ⟨⟨even,(bit m (by omega)).mp hit,(dry_iff g).mp window⟩,window⟩

private theorem positive (g : Split u v) (good : Good u v)
    (cert : LastEvenZero u v m ∧ Dry u v (m+1)) :
    LastEvenZero u v m ∧ PaperBound u v
      (if 9 ∣ u ∨ 9 ∣ v then Nine.cost v (m+1) else cost v (m+1)) := by
  refine ⟨cert.1,?_⟩
  split
  · exact Nine.bound g good cert.2
  exact bound g good (by omega) (by omega) cert.2

private theorem negative (g : Split u v) (bad : ¬Good u v)
    (cert : LastEvenZero u v m ∧ Dry u v (m+1)) :
    LastEvenZero u v m ∧ RecurrentError u v :=
  ⟨cert.1,recurrent g (fun sol => bad sol.1)⟩

theorem pair1_5 : LastEvenZero 1 5 18 ∧ PaperBound 1 5 642 := by
  have g : Split 1 5 := by constructor <;> decide
  exact positive g (by decide) (verify (m := 18) (x := 0xa245505)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair7_23 : LastEvenZero 7 23 52 ∧ PaperBound 7 23 2334 := by
  have g : Split 7 23 := by constructor <;> decide
  exact positive g (by decide) (verify (m := 52) (x := 0x28aaaa2aaa092829ac25a4273)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair11_15 : LastEvenZero 11 15 142 ∧ PaperBound 11 15 3474 := by
  have g : Split 11 15 := by constructor <;> decide
  exact positive g (by decide) (verify (m := 142) (x := 0x28a08a2eaa22aba2880026fa200abea002be28022f3)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair1_9 : LastEvenZero 1 9 332 ∧ PaperBound 1 9 6696 := by
  have g : Split 1 9 := by constructor <;> decide
  exact positive g (by decide) (verify (m := 332) (x := 0x2a8a9224a92a485284a9224a12a4892a4a9224a12a485284a9224a12a485284a9224a12a4892a4a92a4a10a5)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair9_17 : LastEvenZero 9 17 108 ∧ PaperBound 9 17 3288 := by
  have g : Split 9 17 := by constructor <;> decide
  exact positive g (by decide) (verify (m := 108) (x := 0x2a2a8a8a1a929224a0aca9a82021ee0808f3)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair9_25 : LastEvenZero 9 25 92 ∧ PaperBound 9 25 3624 := by
  have g : Split 9 25 := by constructor <;> decide
  exact positive g (by decide) (verify (m := 92) (x := 0xa28a28a288aba80ba80aca0aba8098a08f3)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair1_3 : LastEvenZero 1 3 2 ∧ RecurrentError 1 3 := by
  have g : Split 1 3 := by constructor <;> decide
  exact negative g (by decide) (verify (m := 2) (x := 0x85)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair7_51 : LastEvenZero 7 51 412 ∧ RecurrentError 7 51 := by
  have g : Split 7 51 := by constructor <;> decide
  exact negative g (by decide) (verify (m := 412) (x := 0xa28a28a2aa28228a2aaa8aa0b28a2a228a2aa08ea2b28aa82a8a2aa08ea0b28a28228a2aa8aea0ba8a282aaa2aa08e22b28208a28a2ba009ac22a2ba82da4273)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

theorem pair33_49 : LastEvenZero 33 49 880 ∧ RecurrentError 33 49 := by
  have g : Split 33 49 := by constructor <;> decide
  exact negative g (by decide) (verify (m := 880) (x := 0x2aaaaaa2aa2a8aaa0aa28aaab2aa28aa8228828a88aaae28b2aaa8a280a8a0aaa8aa8fa8aa8aa82aa828a88a29eaaba8a20a2802aa08a2caaab28a08a2822aa22a3aa2aeeaa0a8a080a888a7aba9b28828200220228368eacc2e0a8a09888808f80abb3b83ea826200020e0abecee8b0a00880800aa18f39b2af3)
    g (by decide) (by decide +kernel) (by decide) (by decide +kernel))

end IMark.Long.OddPulse.Examples
