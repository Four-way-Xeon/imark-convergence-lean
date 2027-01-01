import IMark.Research.RayExitEdit

/-!
# Testing an edited band and a genuine band

The artificially edited band passes for every large endpoint of
either shape. The actual example P=118 instead has first return 128.
-/

namespace IMark.Long.Rank.Phase14.Exit

namespace Edit

variable {P x : Nat}

def tape (P : Nat) : Tape :=
  fun x => decide (x=P ∨ x%5=1 ∨ x%5=4)

private theorem correct (_size : 17 ≤ P) (i : Nat) (lo : P < 3*i) (hi : i ≤ P) :
    clip P (tape P) i = true ↔ Changed P i := by
  have no : ¬ Hole P i := by unfold Hole; omega
  simp [clip,lo,hi,tape,Changed,Plain,no]

theorem no_alert (size : 17 ≤ P) (shape : Shape P) (x : Nat) :
    alert P (tape P) x ≠ true := by
  rw [ne_eq,alert,decide_eq_true_eq]
  rintro ⟨lo,hi,_,m,a⟩
  have c : Changed P x := by
    apply (allowed_turn (t := layer P (clip P (tape P)) 5)
      (changed_rule size shape lo) ?_).mp a
    intro y edge
    have lt := edge.lower (by omega)
    refine layers_sound (N := x) (fun _ l => changed_rule size shape l)
      ?_ (correct size) (by omega) (edge.margin (by omega) lo) lt (by omega) (depth_le _ _)
    intro z l _ mz changed
    have := (only_exception size shape z).mp ⟨(edited_zero size shape z).mpr changed,mz⟩
    omega
  have := (only_exception size shape x).mp ⟨(edited_zero size shape x).mpr c,m⟩
  omega

/-- Acceptance alone cannot certify that the supplied band is genuine. -/
theorem accepts (size : 17 ≤ P) (shape : Shape P) : finalTest P (tape P) = true := by
  simp only [finalTest,scan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨⟨shape,(correct size P (by omega) (by omega)).mpr (.inl rfl)⟩,by omega,
    fun i _ => by rw [Bool.not_eq_true',←Bool.not_eq_true]; exact no_alert size shape _⟩

end Edit

namespace Sample

private def bits : Nat := 384647354229334726742333843305009317
def tape (x : Nat) := bits.testBit x

set_option maxRecDepth 2048 in
theorem band : Band 118 tape := by
  intro i _ hi
  simpa [tape] using Sparse.base_sound (by decide) (by decide)
    (by decide +kernel : Sparse.baseOK 1 4 120 bits = true) i (by change i < 120; omega)

set_option maxRecDepth 4096 in
theorem first : alert 118 tape 128 = true ∧ ∀ y, y < 128 → alert 118 tape y ≠ true := by
  have earlier : ∀ y ∈ List.range 128, alert 118 tape y ≠ true := by decide +kernel
  exact ⟨by decide +kernel,fun y hy => earlier y (List.mem_range.mpr hy)⟩

theorem actual : Bad 128 ∧ Gap 118 128 := ((first_alert band (by decide)).mp first).2

theorem comparison : finalTest 118 (Edit.tape 118) = true ∧ finalTest 118 tape = false := by
  refine ⟨Edit.accepts (by decide) (by unfold Edit.Shape; decide),?_⟩
  rw [←Bool.not_eq_true,finalTest_iff band]
  exact fun h => h.clear _ (by decide : 118 < 128) actual.1

end Sample
end IMark.Long.Rank.Phase14.Exit
