import IMark.Research.OddOrderFiveRows

/-!
# A pointwise family missing entire zero progressions

For every odd k, steps 5·3^k and 25·3^k converge pointwise although
two of their five distinguished progressions are never zero.
Thus the coprimality assumption in the primitive criterion matters.
Uniform convergence holds precisely for even k, including zero.
-/

namespace IMark.Long.OddOrder.Five
variable {k n : Nat}

private theorem centre (row : n%6=3) (d : 5 ∣ n) :
    ∃ i, Reset 3 5 25 (n+i*(5+25)) := by
  have g : Pair 3 1 5 0 := by constructor <;> decide
  have h : Rank.Pointwise (3*1) (3*5) := SixWaves.all_pointwise 1
  obtain ⟨i,r⟩ := g.full_needs.1 h (n/5) (by omega)
  refine ⟨i,?_⟩
  have s := (scale_reset (d:=5) (n:=n/5+i*(1+5)) g (by decide) (by omega)).mpr r
  rw [show 5*(n/5+i*(1+5))=n+i*(5+25) by omega] at s
  exact s

private theorem halves (l : 505≤n) (row : n%6=3)
    (r : n%5=2 ∨ n%5=3) (e : n%4=1) : Jump 3 5 25 n :=
  ⟨unit_zero (by omega) (by omega) (by omega) (by omega),
   unit_zero (by omega) (by omega) (by omega) (by omega)⟩

theorem recurs : Recurring 3 5 25 := by
  intro n row
  by_cases d : 5 ∣ n
  · exact centre row d
  by_cases low : n%5=1 ∨ n%5=4
  · exact ⟨2*(n/3)+90,.inl ((labels _).1 (by unfold high;omega))⟩
  have high (i : Nat) : (n+i*(5+25))%5=2 ∨ (n+i*(5+25))%5=3 := by
    rw [show 5+25=6*5 by rfl,← Nat.mul_assoc,Nat.add_mul_mod_self_right]
    omega
  by_cases e : n%4=1
  · exact ⟨20,.inr (halves (by omega) (by omega) (high _) (by omega))⟩
  exact ⟨21,.inr (halves (by omega) (by omega) (high _) (by omega))⟩

theorem misses (odd : ¬2 ∣ k) (l : low n) : ¬Z (3^k) 5 25 n := by
  have proj := (cone_projection (x:=5) (y:=25) odd (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)).1 n
  exact mt proj.mp ((labels _).2 l)

/-- The true-zero criterion fails for these non-coprime reduced steps. -/
theorem counterexample (odd : ¬2 ∣ k) :
    Rank.Pointwise (3^k*5) (3^k*25) ∧ Recurring (3^k) 5 25 ∧
    ¬Live (3^k) 5 25 ∧ ¬Uniform (3^k*5) (3^k*25) := by
  have proj := cone_projection (x:=5) (y:=25) odd (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have point := (proj.2.2 (by decide)).mpr ((pair.pointwise_iff (by decide)).mpr recurs)
  have main := pointwise_criterion (x:=5) (y:=25) odd (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨point,main.1.mp point,?_,main.2.2.2⟩
  intro live
  obtain ⟨i,z⟩ := live 9 (by decide)
  exact misses odd (by unfold low;omega) z

private def bits0 := 0xaa8a2a22aaa0e88a2c8b8268b20888a2c93

theorem initial : value 5 25 90 = 0 ∧ OddPulse.Dry 5 25 91 := by
  have known := Sparse.base_sound (u:=5) (v:=25) (n:=141) (x:=bits0)
    (by decide) (by decide) (by decide +kernel)
  have ok (n : Nat) (l : n<141) : bits0.testBit n = true ↔ value 5 25 n = 0 := by
    simpa using known n l
  refine ⟨(ok _ (by decide)).mp (by decide +kernel),?_⟩
  intro n l r e z
  have dry : ∀ i : Fin 25, bits0.testBit (92+2*i.val) = false := by decide +kernel
  let i : Fin 25 := ⟨(n-92)/2,by omega⟩
  have eq : 92+2*i.val=n := by unfold i; simp only; omega
  have h := dry i
  rw [eq] at h
  exact Bool.false_ne_true (h.symm.trans ((ok _ (by omega)).mpr z))

theorem classification (k : Nat) :
    Rank.Pointwise (3^k*5) (3^k*25) ∧
    ((∃ c, PaperBound (3^k*5) (3^k*25) c) ↔ 2 ∣ k) := by
  have bound : (∃ c, PaperBound (3^k*5) (3^k*25) c) ↔ 2 ∣ k := by
    by_cases pos : 0<k
    · rw [OddOrder.classification pos (by decide : 5<25) (by decide) (by decide)]
      omega
    rw [show k=0 by omega]
    exact iff_of_true ⟨_,OddPulse.Nine.bound (by constructor <;> decide)
      (by decide) initial.2⟩ (by decide)
  refine ⟨?_,bound⟩
  by_cases even : 2 ∣ k
  · have hp : 0<3^k := Nat.pow_pos (by decide)
    exact pointwise_of_bound (by omega) (by omega) (bound.mpr even)
  exact (counterexample even).1

end IMark.Long.OddOrder.Five
