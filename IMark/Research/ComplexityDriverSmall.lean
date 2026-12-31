import IMark.Research.ComplexityDriverSizes
import IMark.Research.ComplexityAutomatic

/-!
# An unconditional 10,000-state lower bound in six bases

A finite state machine predicting the outcomes, or the full Grundy
sequence, of either starred game must have at least 10,000 states in
any of the listed bases. No requirement is imposed at heap zero or
on inputs with leading zeroes. The underlying finite lower bounds do
not imply nonautomaticity.
-/

namespace IMark.Driven.Distinct

open IMark.Long IMark.Long.Complexity

variable {u v b N L P n m : Nat} {f : Nat → Nat}

theorem Lower.weaken (h : Lower u v P n) (hm : m ≤ n) :
    Lower u v P m := fun _ _ he => Nat.le_trans hm (h _ _ he)

def Bases (b : Nat) : Prop := b ∈ [2,3,4,6,10,16]

private theorem scale_exists (g : Rank.Star u v) (hb : Bases b) :
    ∃ k, Lower u v (b^k) 10000 := by
  have h₂ : Lower u v 256 10000 := by
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact size14_256.weaken (by decide)
    · exact size23_256.weaken (by decide)
  have h₃ : Lower u v 243 10000 := by
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact size14_243.weaken (by decide)
    · exact size23_243.weaken (by decide)
  have h₆ : Lower u v 216 10000 := by
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact size14_216.weaken (by decide)
    · exact size23_216.weaken (by decide)
  have h₁₀ : Lower u v 100 10000 := by
    rcases g with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact size14_100.weaken (by decide)
    · exact size23_100.weaken (by decide)
  simp only [Bases,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨8,h₂⟩
  · exact ⟨5,h₃⟩
  · exact ⟨4,h₂⟩
  · exact ⟨3,h₆⟩
  · exact ⟨2,h₁₀⟩
  · exact ⟨2,h₂⟩

/-- The nonzero output labels may be arbitrary. -/
theorem ten_thousand (g : Rank.Star u v) (hb : Bases b) (A : DigitMachine b N f)
    (h : ∀ n, 0 < n → (f n = 0 ↔ value u v n = 0)) : 10000 ≤ N := by
  obtain ⟨k,hk⟩ := scale_exists g hb
  simp only [Bases,List.mem_cons,List.not_mem_nil,or_false] at hb
  have hbase : 1 < b := by omega
  apply hk N A.state
  intro x y hx hy e i hi
  have hp : 0 < b^k := Nat.pow_pos (by omega)
  have h₁ := Nat.mul_pos hp hx
  have h₂ := Nat.mul_pos hp hy
  rw [← h _ (by omega),← h _ (by omega),A.aligned_blocks hbase hx hy e hi]

theorem full_values (g : Rank.Star u v) (hb : Bases b)
    (A : DigitMachine b N (value u v)) : 10000 ≤ N :=
  ten_thousand g hb A fun _ _ => Iff.rfl

theorem outcomes (g : Rank.Star u v) (hb : Bases b) (hbase : 1 < b)
    (A : Gaps.Machine b N) (h : A.Reads hbase (Rank.bit 0 (value u v))) :
    10000 ≤ N := by
  let F := fun n => if value u v n = 0 then 0 else 1
  let D : DigitMachine b N F := {
    state := A.run hbase
    step := A.step
    read := fun q => if A.final q then 0 else 1
    update := fun _ hn d => A.advance hbase hn d
    correct := by
      intro n hn
      have he := h n hn
      simp only [Rank.bit,Gaps.Machine.output] at he
      rw [← he]
      simp [F]
  }
  exact ten_thousand g hb D (by simp [F])

/-- Every smaller outcome candidate must return the inconclusive result,
regardless of how large a prefix-verification certificate is attempted. -/
theorem no_small_certificate (g : Rank.Star u v) (hb : Bases b) (hbase : 1 < b)
    (C : Candidate b N) (hn : N < 10000) (L : Nat) :
    C.zeroVerdict hbase g L = none := by
  cases he : C.zeroVerdict hbase g L with
  | none => rfl
  | some ans =>
    obtain ⟨h₀,hf⟩ := (C.zero_conclusive hbase g).mp ⟨L,ans,he⟩
    obtain ⟨_,hk⟩ := scale_exists g hb
    exact False.elim (Nat.not_le_of_lt hn (candidate C hbase h₀ hf hk))

end IMark.Driven.Distinct
