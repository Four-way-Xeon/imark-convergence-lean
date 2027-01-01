import IMark.Research.RayExitBack
import IMark.Research.RayExitAdvance

/-!
# A finite test with no minimum cutoff

No intrinsic exception above P is equivalent to no such exception up to
4P+20. All but a sparse subset of the last quarter can be omitted.
The numerical bound is sufficient, with no claim of optimality.
-/

namespace IMark.Long.Rank.Phase14.Exit

variable {P x : Nat}

/-- A sparse subset of the ordinary test interval. -/
def Probe (P x : Nat) :=
  x ≤ 3*P+4 ∨ (x%30=18 ∧ x ≤ 3*P+54) ∨
  (x%360=48 ∧ x ≤ 4*P+20) ∨ (x%360=228 ∧ x+40 ≤ 4*P)

private def bits : Nat :=
  1816405693310301813874072583433235562230407010407789760677

set_option maxRecDepth 2048 in
private theorem small (lo : P < 119) : ∃ y, P < y ∧ y ≤ 3*P+4 ∧ Bad y := by
  have table (i : Nat) (h : i < 192) : bits.testBit i = true ↔ Z i := by
    simpa using Sparse.base_sound (by decide) (by decide)
      (by decide +kernel : Sparse.baseOK 1 4 192 bits = true) i h
  by_cases a : P < 2
  · exact ⟨2,a,by omega,(table _ (by decide)).mp (by decide +kernel),by omega⟩
  by_cases b : P < 7
  · exact ⟨7,b,by omega,(table _ (by decide)).mp (by decide +kernel),by omega⟩
  by_cases c : P < 25
  · exact ⟨25,c,by omega,(table _ (by decide)).mp (by decide +kernel),by omega⟩
  by_cases d : P < 78
  · exact ⟨78,d,by omega,(table _ (by decide)).mp (by decide +kernel),by omega⟩
  exact ⟨185,by omega,by omega,(table _ (by decide)).mp (by decide +kernel),by omega⟩

theorem first_probe (hit : Bad x) (_lo : P < x)
    (gap : ∀ y, P < y → y < x → ¬Bad y) : x ≤ 4*P+20 ∧ Probe P x := by
  by_cases short : P < 119
  · obtain ⟨y,a,b,c⟩ := small short
    have := Nat.le_of_not_gt fun lt => gap y a lt c
    exact ⟨by omega,.inl (by omega)⟩
  by_cases near : x ≤ 3*P+4
  · exact ⟨by omega,.inl near⟩
  obtain ⟨y,lt,b,link⟩ := Prior.earlier (by omega) hit
  have le : y ≤ P := Nat.le_of_not_gt fun gt => gap y gt lt b
  unfold Link at link
  unfold Probe
  omega

theorem sparse_test : Clear P ↔
    ∀ x, P < x → x ≤ 4*P+20 → Probe P x → ¬ Bad x := by
  refine ⟨fun h x lo _ _ => h x lo,?_⟩
  intro test x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro lo hit
    have probe := first_probe hit lo (fun y a b => ih y b a)
    exact test x lo probe.1 probe.2 hit

theorem interval_test : Clear P ↔ ∀ x, P < x → x ≤ 4*P+20 → ¬Bad x := by
  exact ⟨fun h x lo _ => h x lo,fun t => sparse_test.mpr (fun x lo hi _ => t x lo hi)⟩

/-- The candidate endpoint is determined by finite data. -/
theorem last_test : Last P ↔
    Bad P ∧ (P%10=7 ∨ P%30=28) ∧
      ∀ x, P < x → x ≤ 4*P+20 → Probe P x → ¬Bad x :=
  ⟨fun h => ⟨h.hit,h.shape,sparse_test.mp h.clear⟩,
    fun h => ⟨h.1,sparse_test.mpr h.2.2⟩⟩

theorem pointwise_iff : Pointwise 1 4 ↔
    ∀ P, ∃ x, P < x ∧ x ≤ 4*P+20 ∧ Probe P x ∧ Bad x := by
  constructor
  · intro yes P
    apply Classical.byContradiction
    intro no
    exact ((sparse_test (P := P)).mpr
      (fun x l u q z => no ⟨x,l,u,q,z⟩)).failure yes
  intro all
  apply Classical.byContradiction
  intro fail
  obtain ⟨P,h⟩ := failure_iff_last.mp fail
  obtain ⟨x,lo,_,_,b⟩ := all P
  exact h.clear _ lo b

end IMark.Long.Rank.Phase14.Exit
