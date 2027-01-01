import IMark.Research.RayExitPrior

/-!
# All affine cases of the sparse predecessor rule

The encoding is the same as in RayExitAdvance. The parameter k
in a heap a*k+b is arbitrary, and tag 7 is now the negation of
the claimed earlier witness. The two short case splits are
checked in both directions by the same unit proof checker.
-/

namespace IMark.Long.Rank.Phase14.Exit
namespace Prior

open ResidueHits

private def atHeap (a b tag : Nat) := 8*(a*10000000+b)+tag

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private def steps30x0 : List Step := [
  ([],[
    1, atHeap 30 28 7, atHeap 30 25 7, atHeap 30 29 6, atHeap 30 30 2])]

private theorem at30x0 : Back 30 0 := sound (data := steps30x0) (by decide +kernel)

private def steps30x2 : List Step := [
  ([],[
    1, atHeap 30 30 7, atHeap 30 27 7, atHeap 30 31 6, atHeap 30 32 2])]

private theorem at30x2 : Back 30 2 := sound (data := steps30x2) (by decide +kernel)

private def steps30x5 : List Step := [
  ([],[
    1, atHeap 30 30 7, atHeap 30 27 7, atHeap 30 31 6, atHeap 30 35 3])]

private theorem at30x5 : Back 30 5 := sound (data := steps30x5) (by decide +kernel)

private def steps30x8 : List Step := [
  ([],[
    1, atHeap 30 28 7, atHeap 30 25 7, atHeap 30 29 6, atHeap 30 33 3,
    atHeap 30 30 2, atHeap 15 17 7, atHeap 30 34 6, atHeap 30 38 3])]

private theorem at30x8 : Back 30 8 := sound (data := steps30x8) (by decide +kernel)

private def steps30x10 : List Step := [
  ([],[
    atHeap 30 37 7, 1, atHeap 30 40 3, atHeap 30 28 7, atHeap 30 25 7,
    atHeap 30 29 6, atHeap 30 33 3, atHeap 30 37 6])]

private theorem at30x10 : Back 30 10 := sound (data := steps30x10) (by decide +kernel)

private def steps30x12 : List Step := [
  ([],[
    1, atHeap 30 40 7, atHeap 30 37 7, atHeap 30 41 6, atHeap 30 42 2])]

private theorem at30x12 : Back 30 12 := sound (data := steps30x12) (by decide +kernel)

private def steps30x15 : List Step := [
  ([],[
    1, atHeap 30 40 7, atHeap 30 37 7, atHeap 30 41 6, atHeap 30 45 3])]

private theorem at30x15 : Back 30 15 := sound (data := steps30x15) (by decide +kernel)

private def steps30x20 : List Step := [
  ([],[
    1, atHeap 30 48 7, atHeap 30 45 7, atHeap 30 49 6, atHeap 30 50 2])]

private theorem at30x20 : Back 30 20 := sound (data := steps30x20) (by decide +kernel)

private def steps30x22 : List Step := [
  ([],[
    1, atHeap 30 50 7, atHeap 30 47 7, atHeap 10 17 7, atHeap 30 51 6,
    atHeap 30 52 2])]

private theorem at30x22 : Back 30 22 := sound (data := steps30x22) (by decide +kernel)

private def steps30x25 : List Step := [
  ([],[
    1, atHeap 30 50 7, atHeap 30 47 7, atHeap 10 17 7, atHeap 30 51 6,
    atHeap 30 55 3])]

private theorem at30x25 : Back 30 25 := sound (data := steps30x25) (by decide +kernel)

private def steps30x28 : List Step := [
  ([],[
    1, atHeap 30 48 7, atHeap 30 45 7, atHeap 30 49 6, atHeap 30 53 3,
    atHeap 30 50 2, atHeap 15 27 7, atHeap 10 18 7, atHeap 30 54 6, atHeap 30 58 3])]

private theorem at30x28 : Back 30 28 := sound (data := steps30x28) (by decide +kernel)

private def steps60x7 : List Step := [
  ([],[
    1, atHeap 60 65 7, atHeap 30 28 7, atHeap 30 25 7, atHeap 30 29 6,
    atHeap 30 30 2, atHeap 30 27 7, atHeap 30 31 6, atHeap 60 62 4, atHeap 30 33 3,
    atHeap 20 22 7, atHeap 60 66 6, atHeap 60 67 2])]

private theorem at60x7 : Back 60 7 := sound (data := steps60x7) (by decide +kernel)

private def steps60x17 : List Step := [
  ([],[
    1, atHeap 60 75 7, atHeap 60 72 7, atHeap 30 38 7, atHeap 60 76 6,
    atHeap 60 77 2])]

private theorem at60x17 : Back 60 17 := sound (data := steps60x17) (by decide +kernel)

private def steps60x37 : List Step := [
  ([],[
    1, atHeap 60 95 7, atHeap 60 92 7, atHeap 30 48 7, atHeap 20 32 7,
    atHeap 60 96 6, atHeap 60 97 2])]

private theorem at60x37 : Back 60 37 := sound (data := steps60x37) (by decide +kernel)

private def steps60x47 : List Step := [
  ([],[
    1, atHeap 60 105 7, atHeap 60 102 7, atHeap 30 48 7, atHeap 30 45 7,
    atHeap 30 49 6, atHeap 30 53 3, atHeap 60 106 6, atHeap 60 107 2])]

private theorem at60x47 : Back 60 47 := sound (data := steps60x47) (by decide +kernel)

private def steps90x18 : List Step := [
  ([],[
    atHeap 30 37 7, 1, atHeap 90 108 5, atHeap 30 28 7, atHeap 30 25 7,
    atHeap 30 29 6, atHeap 30 33 3, atHeap 30 37 6])]

private theorem at90x18 : Back 90 18 := sound (data := steps90x18) (by decide +kernel)

private def steps90x57 : List Step := [
  ([],[
    atHeap 30 50 7, 1, atHeap 90 147 5, atHeap 30 48 7, atHeap 30 49 6,
    atHeap 30 46 2, atHeap 30 58 7, atHeap 30 57 7, atHeap 30 52 7, atHeap 30 53 6,
    atHeap 30 54 2, atHeap 30 58 6, atHeap 15 29 3, atHeap 30 50 6])]

private theorem at90x57 : Back 90 57 := sound (data := steps90x57) (by decide +kernel)

private def steps90x78 : List Step := [
  ([],[
    1, atHeap 90 158 7, atHeap 90 155 7, atHeap 30 48 7, atHeap 30 45 7,
    atHeap 30 49 6, atHeap 30 53 3, atHeap 90 159 6, atHeap 90 163 3, atHeap 90 160 2,
    atHeap 45 82 7, atHeap 90 164 6, atHeap 90 168 3])]

private theorem at90x78 : Back 90 78 := sound (data := steps90x78) (by decide +kernel)

private def steps90x87 : List Step := [
  ([200000040],[
    atHeap 30 62 7, atHeap 30 58 7, 1, atHeap 90 177 5, atHeap 30 59 6,
    atHeap 30 55 2, atHeap 30 60 7, atHeap 30 56 2, atHeap 30 60 6, atHeap 15 30 2,
    atHeap 30 58 6, atHeap 30 61 3, atHeap 15 31 2, atHeap 30 62 6]),
  ([200000041],[
    atHeap 90 168 7, atHeap 90 167 7, 1, atHeap 90 177 2, atHeap 90 160 7,
    atHeap 90 157 7, atHeap 90 161 6, atHeap 90 165 3, atHeap 90 169 6, atHeap 90 173 3,
    atHeap 90 170 2, atHeap 45 87 7, atHeap 30 58 7, atHeap 90 174 6, atHeap 90 175 2,
    atHeap 90 172 7, atHeap 90 176 6, atHeap 45 88 3, atHeap 90 177 5, atHeap 30 59 6,
    atHeap 30 56 2, atHeap 90 168 6, atHeap 90 162 2, atHeap 30 65 7, atHeap 30 62 7,
    atHeap 10 21 2, atHeap 30 63 6, atHeap 30 64 2, atHeap 30 65 6, atHeap 30 61 3,
    atHeap 10 20 2, atHeap 30 57 6, atHeap 90 159 5, atHeap 90 163 6, atHeap 90 164 2]),
  ([],[
    8, 0])]

private theorem at90x87 : Back 90 87 := sound (data := steps90x87) (by decide +kernel)

private def steps180x27 : List Step := [
  ([1200000134],[
    atHeap 60 68 7, 1, atHeap 180 207 2, atHeap 180 205 7, atHeap 90 100 7,
    atHeap 90 97 7, atHeap 90 101 6, atHeap 180 202 4, atHeap 180 206 6, atHeap 90 103 3,
    atHeap 90 98 7, atHeap 90 95 7, atHeap 90 99 6, atHeap 30 34 2, atHeap 60 68 6,
    atHeap 60 66 4, atHeap 60 67 6, atHeap 60 64 2]),
  ([1200000135],[
    atHeap 60 70 7, 1, atHeap 180 207 5, atHeap 60 72 7, atHeap 60 71 3,
    atHeap 60 68 7, atHeap 60 75 7, atHeap 60 73 6, atHeap 60 74 2, atHeap 60 75 6,
    atHeap 20 25 2, atHeap 60 72 6, atHeap 30 36 2, atHeap 60 70 6, atHeap 180 207 2,
    atHeap 180 205 7, atHeap 90 100 7, atHeap 90 97 7, atHeap 90 101 6, atHeap 180 202 4,
    atHeap 180 206 6, atHeap 90 103 3, atHeap 90 98 7, atHeap 90 95 7, atHeap 90 99 6,
    atHeap 60 66 4]),
  ([],[
    8, 0])]

private theorem at180x27 : Back 180 27 := sound (data := steps180x27) (by decide +kernel)

private def steps180x117 : List Step := [
  ([],[
    1, atHeap 180 295 7, atHeap 180 292 7, atHeap 90 148 7, atHeap 180 296 6,
    atHeap 180 297 2])]

private theorem at180x117 : Back 180 117 := sound (data := steps180x117) (by decide +kernel)

private def steps180x138 : List Step := [
  ([],[
    atHeap 60 88 7, atHeap 60 92 7, 1, atHeap 180 318 4, atHeap 90 158 7,
    atHeap 90 148 7, atHeap 90 145 7, atHeap 90 149 6, atHeap 90 150 2, atHeap 90 147 7,
    atHeap 90 151 6, atHeap 90 155 3, atHeap 90 159 6, atHeap 30 53 3, atHeap 60 97 7,
    atHeap 60 98 7, atHeap 60 98 6, atHeap 60 94 2, atHeap 60 97 6, atHeap 60 96 4,
    atHeap 30 49 6, atHeap 30 46 2, atHeap 60 92 6, atHeap 60 91 3, atHeap 30 45 2,
    atHeap 60 88 6, atHeap 60 94 4, atHeap 30 47 6, atHeap 60 86 4, atHeap 180 318 3,
    atHeap 180 298 4, atHeap 180 295 7, atHeap 180 299 6, atHeap 180 303 3, atHeap 180 300 2,
    atHeap 90 152 2, atHeap 180 304 6, atHeap 180 305 2, atHeap 180 297 7, atHeap 180 301 6,
    atHeap 180 302 2, atHeap 90 153 3, atHeap 60 100 7, atHeap 60 101 6, atHeap 60 102 2,
    atHeap 180 306 6, atHeap 180 310 3, atHeap 90 157 7, atHeap 180 314 6, atHeap 180 313 3,
    atHeap 180 308 3, atHeap 180 309 6, atHeap 60 103 3, atHeap 60 95 7, atHeap 60 99 6,
    atHeap 20 33 3, atHeap 60 87 6, atHeap 60 84 2])]

private theorem at180x138 : Back 180 138 := sound (data := steps180x138) (by decide +kernel)

private def steps360x48 : List Step := [
  ([],[
    1, atHeap 360 408 5, atHeap 120 130 7, atHeap 120 127 7, atHeap 120 131 6,
    atHeap 120 135 3, atHeap 120 132 2, atHeap 120 136 6, atHeap 60 68 2, atHeap 120 128 7,
    atHeap 60 68 3, atHeap 120 128 6, atHeap 120 124 2, atHeap 120 127 6, atHeap 120 126 4,
    atHeap 60 67 6, atHeap 90 97 7, atHeap 180 187 7, atHeap 180 178 7, atHeap 180 175 7,
    atHeap 180 179 6, atHeap 180 183 3, atHeap 180 187 6, atHeap 180 186 4, atHeap 90 97 6,
    atHeap 90 96 5, atHeap 60 64 6, atHeap 60 61 2, atHeap 60 65 6, atHeap 60 66 2])]

private theorem at360x48 : Back 360 48 := sound (data := steps360x48) (by decide +kernel)

private def steps360x228 : List Step := [
  ([],[
    atHeap 180 318 7, atHeap 180 317 7, atHeap 180 307 7, atHeap 180 298 7, atHeap 180 295 7,
    atHeap 180 299 6, atHeap 180 303 3, atHeap 180 307 6, atHeap 180 310 3, atHeap 180 311 6,
    atHeap 180 312 2, atHeap 180 306 5, 1, atHeap 360 588 5, atHeap 120 190 7,
    atHeap 120 187 7, atHeap 120 191 6, atHeap 120 195 3, atHeap 120 192 2, atHeap 120 196 6,
    atHeap 60 99 2, atHeap 60 103 6, atHeap 180 309 5, atHeap 180 313 6, atHeap 180 314 2,
    atHeap 90 157 7, atHeap 180 306 4, atHeap 90 157 6, atHeap 90 156 5, atHeap 60 98 4,
    atHeap 30 53 6, atHeap 90 159 5, atHeap 60 106 4, atHeap 180 318 6])]

private theorem at360x228 : Back 360 228 := sound (data := steps360x228) (by decide +kernel)

private structure Case where
  d : Nat
  r : Nat
  back : Back d r

private def checks : List Case := [
  ⟨30,0,at30x0⟩,
  ⟨30,2,at30x2⟩,
  ⟨30,5,at30x5⟩,
  ⟨30,8,at30x8⟩,
  ⟨30,10,at30x10⟩,
  ⟨30,12,at30x12⟩,
  ⟨30,15,at30x15⟩,
  ⟨30,20,at30x20⟩,
  ⟨30,22,at30x22⟩,
  ⟨30,25,at30x25⟩,
  ⟨30,28,at30x28⟩,
  ⟨60,7,at60x7⟩,
  ⟨60,17,at60x17⟩,
  ⟨60,37,at60x37⟩,
  ⟨60,47,at60x47⟩,
  ⟨90,18,at90x18⟩,
  ⟨90,57,at90x57⟩,
  ⟨90,78,at90x78⟩,
  ⟨90,87,at90x87⟩,
  ⟨180,27,at180x27⟩,
  ⟨180,117,at180x117⟩,
  ⟨180,138,at180x138⟩,
  ⟨360,48,at360x48⟩,
  ⟨360,228,at360x228⟩]

private theorem complete : ∀ y ∈ List.range 360, (y%5=0 ∨ y%5=2 ∨ y%10=8) →
    ∃ c ∈ checks, 0 < c.d ∧ c.d ∣ 360 ∧ c.d ≤ 360 ∧ y%c.d=c.r := by decide +kernel

theorem earlier {x : Nat} (lo : 360 ≤ x) (hit : Bad x) : Earlier x := by
  obtain ⟨z,r⟩ := hit
  have sub : (x%360)%5=0 ∨ (x%360)%5=2 ∨ (x%360)%10=8 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 360),
        Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 360)]
    exact r
  obtain ⟨c,_,pos,d,le,e⟩ := complete (x%360) (List.mem_range.mpr (by omega)) sub
  rw [Nat.mod_mod_of_dvd _ d] at e
  have root : x = c.d*(x/c.d-1)+(c.d+c.r) := by
    have base := Nat.mod_add_div x c.d
    have div : 1 ≤ x/c.d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have high := Nat.mul_le_mul_left c.d div
    rw [Nat.mul_sub,Nat.mul_one]
    rw [Nat.mul_one] at high
    omega
  rw [root] at z ⊢
  exact c.back _ z

end Prior
end IMark.Long.Rank.Phase14.Exit
