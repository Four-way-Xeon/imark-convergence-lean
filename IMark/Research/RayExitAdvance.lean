import IMark.Research.RayExitCheck

/-!
# Eleven forward implications and two types of possible endpoint

Each line of a certificate is checked by reverse unit propagation.
In a hint `atHeap a b tag`, the heap is a*k+b. Tags 2 through 5
are the negative edges for -1, -4, /2, /3 respectively. Tag 6
is the positive move clause and tag 7 excludes an intrinsic
exception in the forward window. The root is hint 1.
Only residue 15 uses a case split, on the outcome of 30*k+52.
-/

namespace IMark.Long.Rank.Phase14.Exit
namespace Check

open ResidueHits

private def atHeap (a b tag : Nat) := 8*(a*10000000+b)+tag

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def steps0 : List Step := [
  ([],[
    1, atHeap 30 34 3, atHeap 30 31 2, atHeap 30 35 6, atHeap 30 35 7])]

theorem at0 : Advance 0 := sound (data := steps0) (by decide +kernel)

private def steps2 : List Step := [
  ([],[
    1, atHeap 30 36 3, atHeap 30 33 2, atHeap 30 37 6, atHeap 30 37 7])]

theorem at2 : Advance 2 := sound (data := steps2) (by decide +kernel)

private def steps5 : List Step := [
  ([],[
    atHeap 30 40 7, 1, atHeap 30 39 3, atHeap 30 36 2, atHeap 30 40 6,
    atHeap 30 38 7, atHeap 30 37 7, atHeap 30 35 2, atHeap 30 38 6, atHeap 15 20 2])]

theorem at5 : Advance 5 := sound (data := steps5) (by decide +kernel)

private def steps8 : List Step := [
  ([],[
    atHeap 180 228 7, 1, atHeap 30 38 2, atHeap 60 67 7, atHeap 60 58 7,
    atHeap 60 55 7, atHeap 60 59 6, atHeap 60 63 3, atHeap 60 67 6, atHeap 60 66 4,
    atHeap 30 37 6, atHeap 30 36 2, atHeap 30 38 3, atHeap 30 35 6, atHeap 90 93 5,
    atHeap 90 90 7, atHeap 45 47 7, atHeap 90 94 6, atHeap 90 98 3, atHeap 90 95 2,
    atHeap 90 99 6, atHeap 90 103 3, atHeap 90 100 2, atHeap 45 52 7, atHeap 90 104 6,
    atHeap 180 208 4, atHeap 180 205 7, atHeap 180 209 6, atHeap 180 210 2, atHeap 180 207 7,
    atHeap 180 211 6, atHeap 180 215 3, atHeap 180 212 2, atHeap 90 108 5, atHeap 60 72 4,
    atHeap 180 216 6, atHeap 180 220 3, atHeap 180 217 2, atHeap 180 221 6, atHeap 180 222 2,
    atHeap 60 77 7, atHeap 60 76 4, atHeap 60 77 6, atHeap 180 219 5, atHeap 180 223 6,
    atHeap 180 227 3, atHeap 180 224 2, atHeap 90 114 5, atHeap 180 228 6])]

theorem at8 : Advance 8 := sound (data := steps8) (by decide +kernel)

private def steps10 : List Step := [
  ([],[
    atHeap 60 67 7, atHeap 60 58 7, atHeap 60 55 7, atHeap 60 59 6, atHeap 60 63 3,
    atHeap 60 67 6, atHeap 60 66 4, atHeap 60 68 7, 1, atHeap 30 40 2,
    atHeap 30 40 3, atHeap 30 37 6, atHeap 30 38 2, atHeap 60 78 7, atHeap 60 70 3,
    atHeap 60 71 6, atHeap 60 75 3, atHeap 60 72 2, atHeap 60 76 6, atHeap 60 77 2,
    atHeap 60 74 4, atHeap 60 78 6, atHeap 20 26 4, atHeap 30 39 6, atHeap 30 35 2,
    atHeap 60 68 6, atHeap 60 64 4, atHeap 30 42 7, atHeap 30 41 2, atHeap 30 45 7,
    atHeap 30 44 3, atHeap 30 45 6, atHeap 10 15 2, atHeap 30 42 6, atHeap 15 21 3,
    atHeap 30 34 6, atHeap 30 30 2, atHeap 10 15 3, atHeap 30 33 6])]

theorem at10 : Advance 10 := sound (data := steps10) (by decide +kernel)

private def steps12 : List Step := [
  ([],[
    1, atHeap 30 46 3, atHeap 30 43 2, atHeap 30 47 6, atHeap 30 47 7])]

theorem at12 : Advance 12 := sound (data := steps12) (by decide +kernel)

private def steps15 : List Step := [
  ([600000104],[
    atHeap 30 58 7, 1, atHeap 30 49 3, atHeap 30 53 6, atHeap 30 57 3,
    atHeap 30 54 2, atHeap 30 58 6, atHeap 30 50 7, atHeap 30 46 2, atHeap 30 50 6,
    atHeap 15 29 3]),
  ([600000105],[
    atHeap 30 52 3, atHeap 30 47 7, 1, atHeap 30 45 2, atHeap 30 50 7,
    atHeap 30 49 3, atHeap 30 46 2, atHeap 30 50 6, atHeap 15 25 2, atHeap 30 52 2,
    atHeap 30 51 6, atHeap 10 17 2, atHeap 30 48 6]),
  ([],[
    8, 0])]

theorem at15 : Advance 15 := sound (data := steps15) (by decide +kernel)

private def steps18 : List Step := [
  ([],[
    1, atHeap 60 96 4, atHeap 60 88 7, atHeap 60 85 7, atHeap 60 89 6,
    atHeap 60 93 3, atHeap 60 97 6, atHeap 60 97 7])]

theorem at18 : Advance 18 := sound (data := steps18) (by decide +kernel)

private def steps20 : List Step := [
  ([],[
    1, atHeap 30 54 3, atHeap 30 51 2, atHeap 30 55 6, atHeap 30 55 7])]

theorem at20 : Advance 20 := sound (data := steps20) (by decide +kernel)

private def steps22 : List Step := [
  ([],[
    1, atHeap 90 156 5, atHeap 90 138 7, atHeap 90 135 7, atHeap 90 139 6,
    atHeap 90 143 3, atHeap 90 140 2, atHeap 45 72 7, atHeap 30 52 3, atHeap 90 144 6,
    atHeap 90 148 3, atHeap 90 145 2, atHeap 90 149 6, atHeap 90 153 3, atHeap 90 157 6,
    atHeap 90 157 7])]

theorem at22 : Advance 22 := sound (data := steps22) (by decide +kernel)

private def steps25 : List Step := [
  ([],[
    atHeap 60 127 7, atHeap 30 60 7, atHeap 30 57 7, atHeap 30 61 6, atHeap 30 62 2,
    1, atHeap 30 59 3, atHeap 30 56 2, atHeap 30 58 7, atHeap 30 55 2,
    atHeap 30 58 6, atHeap 15 30 2, atHeap 30 60 6, atHeap 10 21 2, atHeap 30 63 6,
    atHeap 60 126 4, atHeap 60 127 6, atHeap 60 123 3, atHeap 60 118 7, atHeap 60 119 6,
    atHeap 60 110 4, atHeap 60 107 7, atHeap 10 20 2, atHeap 30 57 6, atHeap 60 106 4,
    atHeap 60 107 6, atHeap 60 103 3, atHeap 60 98 7, atHeap 60 88 7, atHeap 60 85 7,
    atHeap 60 89 6, atHeap 60 90 2, atHeap 60 87 7, atHeap 60 91 6, atHeap 60 95 3,
    atHeap 60 99 6, atHeap 20 37 3, atHeap 60 111 6, atHeap 60 115 3])]

theorem at25 : Advance 25 := sound (data := steps25) (by decide +kernel)

end Check

open Check

/-- Outside two exceptional residue patterns every intrinsic exception
at x ≥ 30 forces a second one in (x,6x]. -/
theorem advance {x : Nat} (lo : 30 ≤ x) (h : Bad x) (m : x%10 ≠ 7) (e : x%30 ≠ 28) :
    Next x := by
  obtain ⟨hit,res⟩ := h
  have cases : x%30=0 ∨ x%30=2 ∨ x%30=5 ∨ x%30=8 ∨ x%30=10 ∨ x%30=12 ∨ x%30=15 ∨ x%30=18 ∨ x%30=20 ∨ x%30=22 ∨ x%30=25 := by omega
  have aux {r : Nat} (a : Advance r) (eq : x%30=r) : Next x := by
    rw [show x = 30*(x/30-1)+(30+r) by omega] at hit ⊢
    exact a _ hit
  rcases cases with h|h|h|h|h|h|h|h|h|h|h
  · exact aux at0 h
  · exact aux at2 h
  · exact aux at5 h
  · exact aux at8 h
  · exact aux at10 h
  · exact aux at12 h
  · exact aux at15 h
  · exact aux at18 h
  · exact aux at20 h
  · exact aux at22 h
  · exact aux at25 h

/-- A final exception must be an odd mirror or an even event
whose event index is divisible by six. -/
theorem Last.shape {P : Nat} (h : Last P) : P%10=7 ∨ P%30=28 := by
  apply Classical.byContradiction
  intro none
  have large := h.large
  obtain ⟨y,lt,_,hit⟩ := advance (by omega : 30 ≤ P) h.hit (by omega) (by omega)
  exact h.clear _ lt hit

end IMark.Long.Rank.Phase14.Exit
