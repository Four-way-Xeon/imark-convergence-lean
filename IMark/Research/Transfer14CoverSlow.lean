import IMark.Research.Transfer14Cover
import IMark.Research.Transfer14Balance

/-!
# A necessary covering condition involving only zero counts

For any uniform bound c, take the 35 divisors d of 5184. Every base
point n ≥ 8 has an increment below four within one of the intervals
[d·n−4,d·(n+4·stride(c))+2]. A fixed d need not work at every n.
The proof uses no search limit on n.
-/

namespace IMark.Long.Rank.Phase14.Cover

open Balance

variable {c n d b : Nat}

private theorem transfer (hd : d ∣ 432) (hb : b ∈ [3,6,9,12,18,36]) :
    ∃ e, e ∣ 5184 ∧ b*e = 36*d := by
  have h : 36/b ∣ 12 ∧ b*(36/b) = 36 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  refine ⟨(36/b)*d,Nat.mul_dvd_mul h.1 hd,?_⟩
  rw [← Nat.mul_assoc,h.2]

/-- The set of increments below four must meet at least one of the
thirty-five indicated intervals. -/
theorem slow (hn : 8 ≤ n) (hc : PaperBound 1 4 c) :
    ∃ d k, d ∣ 5184 ∧ d*n ≤ k+4 ∧ k ≤ d*(n+4*stride c)+2 ∧
      zeros (k+1) < zeros k + 4 := by
  obtain ⟨q,m,hq,hl,hu,hz,hp⟩ := rise (n := 6*n) (by omega) hc
  have pos : 0 < q := Nat.pos_of_dvd_of_pos hq (by decide)
  have h₀ := Nat.le_mul_of_pos_left (6*n) pos
  obtain ⟨b,hb,k,h₁,h₂,hk⟩ := onset (by omega) hz hp
  obtain ⟨d,hd,he⟩ := transfer hq hb
  have low : b*(d*n) ≤ m+6 := by
    rw [← Nat.mul_assoc,he]
    rw [Nat.mul_left_comm q 6] at hl
    rw [Nat.mul_assoc]
    omega
  have high : m ≤ b*(d*(n+4*stride c)) := by
    rw [← Nat.mul_assoc,he,Nat.mul_assoc]
    have hv := Nat.mul_le_mul_left q
      (show 6*n+21*stride c ≤ 6*(n+4*stride c) by omega)
    rw [Nat.mul_left_comm q 6] at hv
    omega
  refine ⟨d,k,hd,?_,?_,hk⟩
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Equal or faster growth on all the specified windows rules out c. -/
theorem reject (hn : 8 ≤ n)
    (h : ∀ d, d ∣ 5184 → ∀ k, d*n ≤ k+4 → k ≤ d*(n+4*stride c)+2 →
      zeros k + 4 ≤ zeros (k+1)) : ¬ PaperBound 1 4 c := by
  intro hc
  obtain ⟨d,k,hd,hl,hu,hk⟩ := slow hn hc
  exact Nat.not_lt_of_ge (h d hd k hl hu) hk

/-- Joint gaps of arbitrary width give a count-only obstruction to
uniform convergence. -/
theorem no_bound (h : ∀ L, ∃ n, 8 ≤ n ∧ ∀ d, d ∣ 5184 → ∀ k,
    d*n ≤ k+4 → k ≤ d*(n+L)+2 → zeros k+4 ≤ zeros (k+1)) :
    ¬ ∃ c, PaperBound 1 4 c := by
  rintro ⟨c,hc⟩
  obtain ⟨n,hn,hg⟩ := h (4*stride c)
  exact reject hn hg hc

end IMark.Long.Rank.Phase14.Cover
