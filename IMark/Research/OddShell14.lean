import IMark.Research.OddShell14Bridge
import IMark.Research.OddShell14Book
import IMark.Research.Transfer14Balance
import IMark.Research.FiveTest

/-!
# One parity bit detects pointwise convergence in the first starred game

Write F(n) for the number of losing heaps in [5n−1, 15n−1).
Pointwise convergence is equivalent to infinitely many odd F(n).
In that case a change of parity occurs in every explicit bounded-ratio
window below. In the other case F(n) is eventually always even.
-/

namespace IMark.Long.Rank.Phase14.OddShell

open Density IMark.Long.Tracks Balance

variable {n k : Nat}

theorem parity_step (hk : 1 ≤ k) :
    evenAt k ↔ zeros k % 2 = zeros (k+1) % 2 := by
  let g := mark 1 4
  have h₀ := total_add g (5*k-1) (10*k) 15
  have h₁ := total_add g (5*k-1) 5 (10*(k+1))
  rw [show 10*k+15 = 5+10*(k+1) by omega, h₁, show 5*k-1+5 = 5*(k+1)-1 by omega,
    show 5*k-1+10*k = 5*(3*k)-1 by omega, show 15 = 5+(5+5) by decide,
    total_add g (5*(3*k)-1) 5 (5+5), show 5*(3*k)-1+5 = 5*(3*k+1)-1 by omega,
    total_add g (5*(3*k+1)-1) 5 5, show 5*(3*k+1)-1+5 = 5*(3*k+2)-1 by omega] at h₀
  unfold evenAt hits zeros window count
  unfold g at h₀
  omega

/-- A fresh centre hit must create a parity change on a quotient row. -/
theorem onset (hn : 2808 ≤ n) (hz : value 1 4 (5*n) = 0)
    (hp : value 1 4 (5*n-5) ≠ 0) :
    ∃ k, n/216 ≤ k+4 ∧ k ≤ n/3+4 ∧ zeros k % 2 ≠ zeros (k+1) % 2 := by
  apply Classical.byContradiction
  intro no
  have law (k : Nat) (hl : n/216 ≤ k+4) (hu : k ≤ n/3+4) : evenAt k := by
    apply (parity_step (by omega)).mpr
    exact Classical.byContradiction (fun h => no ⟨k,hl,hu,h⟩)
  let x : Witness := ⟨n,hn,law,hz,hp⟩
  exact impossible x.input_ok

private theorem first (hn : 2 ≤ n) (hz : value 1 4 (5*n) = 0) :
    ∃ m, n/2 < m ∧ m ≤ n ∧ value 1 4 (5*m) = 0 ∧ value 1 4 (5*m-5) ≠ 0 := by
  apply Classical.byContradiction
  intro none
  have down (i : Nat) (hi : n/2 ≤ n-i) : value 1 4 (5*(n-i)) = 0 := by
    induction i with
    | zero => exact hz
    | succ i ih =>
      have h := ih (by omega)
      apply Classical.byContradiction
      intro he
      apply none ⟨n-i,by omega,by omega,h,?_⟩
      rwa [show 5*(n-i)-5 = 5*(n-(i+1)) by omega]
  have h₂ := down (n-2*(n/2)) (by omega)
  have h₁ := down (n-n/2) (by omega)
  rw [show 5*(n-(n-2*(n/2))) = 2*(5*(n/2)) by omega] at h₂
  rw [show n-(n-n/2) = n/2 by omega] at h₁
  exact quotient_ne (Or.inl rfl) (by omega) h₂ h₁

/-- Removing the onset condition costs a factor of two. -/
theorem trigger (hn : 5616 ≤ n) (hz : value 1 4 (5*n) = 0) :
    ∃ k, n/432 ≤ k+4 ∧ k ≤ n/3+4 ∧ zeros k % 2 ≠ zeros (k+1) % 2 := by
  obtain ⟨m,hl,hu,he,hp⟩ := first (by omega) hz
  obtain ⟨k,h₁,h₂,chg⟩ := onset (by omega) he hp
  exact ⟨k,by omega,by omega,chg⟩

private theorem game : Star 1 4 := .inl ⟨rfl,rfl⟩

theorem frequent_change (pw : Pointwise 1 4) (N : Nat) :
    ∃ k, N ≤ k ∧ k ≤ 15552*(N+13)+39 ∧ zeros k % 2 ≠ zeros (k+1) % 2 := by
  have any := (Stars.pointwise_iff_five game).mp pw (5*432*(N+13))
  obtain ⟨_,lo,hi,⟨m,rfl⟩,hz⟩ := (Predecessor.window14 _).mp any
  obtain ⟨k,l,h,e⟩ := trigger (by omega) hz
  exact ⟨k,by omega,by omega,e⟩

theorem odd_iff :
    Pointwise 1 4 ↔ ∀ N, ∃ k, N ≤ k ∧ zeros k % 2 = 1 := by
  constructor
  · intro pw N
    obtain ⟨k,l,_,h⟩ := frequent_change pw N
    by_cases e : zeros k % 2 = 1
    · exact ⟨k,l,e⟩
    exact ⟨k+1,by omega,by omega⟩
  intro many
  apply Classical.byContradiction
  intro fail
  obtain ⟨r,b,_,h⟩ := Tail.exact_of_failure fail
  obtain ⟨k,lo,odd⟩ := many b
  have := h k lo
  unfold zeros at odd
  omega

theorem change_iff :
    Pointwise 1 4 ↔ ∀ N, ∃ k, N ≤ k ∧ k ≤ 15552*(N+13)+39 ∧
      zeros k % 2 ≠ zeros (k+1) % 2 := by
  refine ⟨frequent_change,fun many => odd_iff.mpr ?_⟩
  intro N
  obtain ⟨k,l,_,h⟩ := many N
  by_cases e : zeros k % 2 = 1
  · exact ⟨k,l,e⟩
  exact ⟨k+1,by omega,by omega⟩

end IMark.Long.Rank.Phase14.OddShell
