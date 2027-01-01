import IMark.Research.SixWavesSharpChart

/-!
# Twelve certified tail bounds for the initial scales

The zero bits are in increasing heap order from the least significant
bit. The base and the five labels of each chart are checked by Lean's
kernel. Each chart starts five cells before its first numerical input
and ends with five cells whose full values are fixed.
-/

namespace IMark.Long.SixWaves.Sharp.Short
variable {a : Nat}

set_option synthInstance.maxSize 512 in
local instance rowDec (w : Chart) (x n i : Nat) : Decidable (w.Row x n i) := by
  unfold Chart.Row Chart.blocked
  infer_instance

local instance blankDec (w : Chart) (i : Nat) : Decidable (w.Blank i) := by
  unfold Chart.Blank
  infer_instance

local instance validDec (w : Chart) (x s k : Nat) : Decidable (w.Valid x s k) := by
  unfold Chart.Valid
  infer_instance

def bits := 0xa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8e2aa28aa8e28a28aa8e28e38e28e2aa28aa8e28a38aa8e28e28e28e2aa38aa8e28a28aa8e28e38e28e2aa28aa8e28a38aa8e28e28e28e2aa38aa8e28a28aa8e28e38e28e2aa28aa8e28a38aa8e28e28e28e2aa38aa8e28a28aa8a28e38e28e2aa28aa8e28a38aa8e28e28e28e2aa38aa8e28a28aa8e28e38e28e2aa38aa8e28a38aa8a28e28e28e2aa38aa8e28a28aa8e28e38e28e2aa28aa8e28e38e28e38e28e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38e38e38a38e38e38a38e28e38a38e38e38a38e38e38a38e38e38a38a38aa8a2aa38aa8a2aa28aa8a2aa38aa8a2aa28aa8a2aa38aa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8a2aa38aa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8a2aa28aa8a2aa28aa8e2aa28aa8e2aa28aa8e28a28aa8e28e38e28e2aa28aa8e28e38e28e38e28e38a38e38e38a38e28e38a38e38e38a38e38e38a38a38aa8a2aa38aa8a2aa28aa8a2aa28aa8e28e38e38a28e3

theorem base : Sparse.Known 3 15 ⟨0,4096,bits⟩ :=
  Sparse.base_sound (by decide) (by decide) (by decide +kernel)

theorem upto24 (h : a ≤ 24) : Done a 91 :=
  Chart.sound (s := 13) (k := 23)
    (w := ⟨0x2082400,0xdf7db20,0x8a08000,0x75d6400,0xfb8a400⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto164 (h : a ≤ 164) : Done a 227 :=
  Chart.sound (s := 60) (k := 21)
    (w := ⟨0x22aa000,0x1d55d40,0x1440000,0x2aaa080,0x3fea000⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto374 (h : a ≤ 374) : Done a 437 :=
  Chart.sound (s := 130) (k := 21)
    (w := ⟨0x2412000,0x1bedd40,0x1144400,0x2ebaa20,0x3fde400⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto672 (h : a ≤ 672) : Done a 735 :=
  Chart.sound (s := 229) (k := 21)
    (w := ⟨0x2082400,0x1f7db20,0xa28800,0x35d7540,0x3ffac00⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto717 (h : a ≤ 717) : Done a 823 :=
  Chart.sound (s := 244) (k := 36)
    (w := ⟨0x10490410400,0xfb6fbefbe0,0x5100000000,0x1ae98c18e00,0x1f790410400⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto996 (h : a ≤ 996) : Done a 1267 :=
  Chart.sound (s := 337) (k := 91)
    (w := ⟨0x110010000010000010000400,0xea8e28e38e28e38e28e38a20,0xaa8a28a28a28a28a28a28800,0x555555555555555555555440,0xfb8e38e38e38e38e38e38c00⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto1622 (h : a ≤ 1622) : Done a 1685 :=
  Chart.sound (s := 546) (k := 21)
    (w := ⟨0x2a8a800,0x1575560,0x1450000,0x2aaaa00,0x3fda800⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto2561 (h : a ≤ 2561) : Done a 2624 :=
  Chart.sound (s := 859) (k := 21)
    (w := ⟨0x1510000,0x2aece60,0xa20000,0x1551100,0x3f30000⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto3912 (h : a ≤ 3912) : Done a 3975 :=
  Chart.sound (s := 1309) (k := 21)
    (w := ⟨0x2082400,0x1f7db20,0xa28800,0x35d7440,0x3ffac00⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto5037 (h : a ≤ 5037) : Done a 5143 :=
  Chart.sound (s := 1684) (k := 36)
    (w := ⟨0x10490410400,0xfb6fbefbe0,0x5100000000,0x1ae98c18e00,0x1f790410400⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto7476 (h : a ≤ 7476) : Done a 7747 :=
  Chart.sound (s := 2497) (k := 91)
    (w := ⟨0x110010000010000010000400,0xea8e28e38e28e38e28e38a20,0xaa8a28a28a28a28a28a28800,0x555555555555555555555440,0xfb8e38e38e38e38e38e38c00⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem upto7684 (h : a ≤ 7684) : Done a 7759 :=
  Chart.sound (s := 2567) (k := 25)
    (w := ⟨0x14440000,0x2baa38a0,0x22a00000,0x15550100,0x3ee40000⟩)
    base (by omega) (by decide) (by decide) (by omega) (by decide) (by decide +kernel)

theorem initial (h : a ≤ 7684) :
    ∃ t, Done a t ∧ 2*t ≤ 3*a+380 ∧ (2*t = 3*a+380 → a = 718 ∨ a = 5038) := by
  by_cases b : a ≤ 24
  · exact ⟨_,upto24 b,by omega,by omega⟩
  by_cases b : a ≤ 164
  · exact ⟨_,upto164 b,by omega,by omega⟩
  by_cases b : a ≤ 374
  · exact ⟨_,upto374 b,by omega,by omega⟩
  by_cases b : a ≤ 672
  · exact ⟨_,upto672 b,by omega,by omega⟩
  by_cases b : a ≤ 717
  · exact ⟨_,upto717 b,by omega,by omega⟩
  by_cases b : a ≤ 996
  · exact ⟨_,upto996 b,by omega,by omega⟩
  by_cases b : a ≤ 1622
  · exact ⟨_,upto1622 b,by omega,by omega⟩
  by_cases b : a ≤ 2561
  · exact ⟨_,upto2561 b,by omega,by omega⟩
  by_cases b : a ≤ 3912
  · exact ⟨_,upto3912 b,by omega,by omega⟩
  by_cases b : a ≤ 5037
  · exact ⟨_,upto5037 b,by omega,by omega⟩
  by_cases b : a ≤ 7476
  · exact ⟨_,upto7476 b,by omega,by omega⟩
  exact ⟨_,upto7684 h,by omega,by omega⟩

end IMark.Long.SixWaves.Sharp.Short
