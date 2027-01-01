import IMark.Research.OddOrderSixtyFive
import IMark.Research.OppositeEvenOrder
import IMark.Research.OddDichotomy

/-!
# Uniform and pointwise convergence both switch at each factor of three

For steps 3^k and 65·3^k the two notions are equivalent, and hold
precisely for even exponents, including zero. For k positive, the
same classification survives multiplying both steps by any common
factor coprime to six.
-/

namespace IMark.Long.OddOrder
open Tracks
variable {u v a k d : Nat}

/-- Removing the initial restrictions costs only one additional window. -/
theorem pointwise_of_bound (pos : 0 < u) (lt : u < v)
    (b : ∃ c, PaperBound u v c) : Rank.Pointwise u v := by
  obtain ⟨c,cap⟩ := b
  intro a
  refine ⟨a+v+c,?_⟩
  intro f hf m hm
  have legal : Legal u v (a+v) f := by
    refine ⟨fun i hi => hf i (by omega),?_⟩
    intro i hi _
    have mexsize (l : List Nat) : mex l ≤ l.length := by
      have sub : List.range (mex l) ⊆ l := fun _ h => mem_of_lt_mex (List.mem_range.mp h)
      simpa using List.nodup_range.length_le_of_subset sub
    rw [hf _ hi]
    apply Nat.le_trans (mexsize _)
    simp [moves,IMark.moves,divValues,pos,show 0 < v by omega,show u ≤ i by omega,
      show v ≤ i by omega]
  exact cap.tail pos lt legal (real_legal pos lt _) hm

namespace SixtyFive

private def bits0 := 0x28a28aaaaa8a28a28a28a28aa8a2aa28928aaaa28a28a28a24aa8aaaaaaaa8a2a928aa8a2aa28aa8a24a2aaa8a2aa28a28928a2aaaaaaaa28a24a2aa28aa8a2aa28928aaaa28aa8a2aa24a28aaaaaaa28a28928a28a2aa28aa8a24a2aaa8a28a28a2892aa2aaaaaa8a28aa4a2aa28aa8a2aa28928aaaa28aa8a28a24a28aaaaaaaa8a2a928aa8a28a28aa8a24a2aaa8928a28aa8928a2aa92aa8a28a24aaaa294a8a2aa28928aaaa10a28a28a24aa8aa94aaaa8a2a92aaa8910a28a28a24a2aaa452aa28a28928a2a912aaaa28aa4aaaa244a8a28a2a928aaa910a28a28aa4aa8aa44aa928a2892aaa8910a24aaaaa4a2aaa4528928aa292aa80910aa4a284a4aa951452892aa5

theorem initial : value 1 65 1972 = 0 ∧ OddPulse.Dry 1 65 1973 := by
  have known := Sparse.base_sound (u := 1) (v := 65) (n := 2103) (x := bits0)
    (by decide) (by decide) (by decide +kernel)
  have ok (n : Nat) (l : n<2103) : bits0.testBit n = true ↔ value 1 65 n = 0 := by
    simpa using known n l
  refine ⟨(ok _ (by decide)).mp (by decide +kernel),?_⟩
  intro n l r e z
  have dry : ∀ i : Fin 65, bits0.testBit (1974+2*i.val) = false := by decide +kernel
  let i : Fin 65 := ⟨(n-1974)/2,by omega⟩
  have eq : 1974+2*i.val=n := by unfold i; simp only; omega
  have h := dry i
  rw [eq] at h
  exact Bool.false_ne_true (h.symm.trans ((ok _ (by omega)).mpr z))

private theorem unit (q : Nat.gcd d 6 = 1) : 0 < d ∧ d%2=1 ∧ ¬3 ∣ d := by
  have ne (k : Nat) (big : 1 < k) (hd : k ∣ 6) : ¬k ∣ d := by
    intro z
    have t := Nat.dvd_gcd z hd
    rw [q] at t
    exact Nat.not_le_of_lt big (Nat.le_of_dvd (by decide) t)
  have := ne 2 (by decide) (by decide)
  have := ne 3 (by decide) (by decide)
  omega

theorem multiples (positive : 0 < k) (q : Nat.gcd d 6 = 1) :
    (Rank.Pointwise (d*3^k) (d*(3^k*65)) ↔ 2 ∣ k) ∧
    ((∃ c, PaperBound (d*3^k) (d*(3^k*65)) c) ↔ 2 ∣ k) := by
  have ⟨pos,odd,three⟩ := unit q
  have a := Nat.mul_pos pos (Nat.pow_pos (n := k) (by decide : 0 < 3))
  have b : d*3^k < d*(3^k*65) := by rw [← Nat.mul_assoc]; omega
  have bound (even : 2 ∣ k) : ∃ c, PaperBound (d*3^k) (d*(3^k*65)) c := by
    have h := (Opposite.even_classification positive even (show d<d*65 by omega)
      three (by omega)).mpr (by omega)
    rwa [Nat.mul_comm d (3^k),← Nat.mul_assoc d, Nat.mul_comm d (3^k), Nat.mul_assoc]
  have fails (pw : Rank.Pointwise (d*3^k) (d*(3^k*65))) : 2 ∣ k :=
    Classical.byContradiction fun h => not_pointwise a (scaled h q) pw
  exact ⟨⟨fails,fun e => pointwise_of_bound a b (bound e)⟩,
    ⟨fun w => fails (pointwise_of_bound a b w),bound⟩⟩

theorem classification (k : Nat) :
    (Rank.Pointwise (3^k) (3^k*65) ↔ 2 ∣ k) ∧
    ((∃ c, PaperBound (3^k) (3^k*65) c) ↔ 2 ∣ k) := by
  by_cases positive : 0 < k
  · simpa using multiples positive (by decide : Nat.gcd 1 6 = 1)
  rw [show k=0 by omega]
  have p : ∃ c, PaperBound 1 65 c := ⟨_,OddPulse.Nine.bound
    (by constructor <;> decide) (by decide) initial.2⟩
  exact ⟨iff_of_true (pointwise_of_bound (by decide) (by decide) p) (by decide),
    iff_of_true p (by decide)⟩

end SixtyFive
end IMark.Long.OddOrder
