import IMark.Research.Transfer14FrontCommon

/-!
# An integer potential for extra zeros in the second starred row

Each of eight rows stores the scores of residues modulo 30, with the
least significant byte corresponding to residue zero. A score of 255
disables a state. The finite transport certificate is checked separately.
-/

namespace IMark.Long.Front23

private def row : Nat → Nat
  | 0 => 0x05ffff1b1b05ffff231b04ffff1b1b04ffff231b04ffff231b06ffff1b1b
  | 1 => 0x00ffff121200ffff1a0c00ffff120c00ffff1a0b00ffff1a0c02ffff120c
  | 2 => 0x00ffff050500ffff0e0400ffff0a0400ffff120500ffff120602ffff0606
  | 3 => 0x00ffff020200ffff0a0100ffff0a0200ffff120100ffff120202ffff0302
  | 4 => 0x00ffff010100ffff0a0100ffff0a0200ffff120100ffff120102ffff0101
  | 5 => 0x00ffff010100ffff0a0100ffff0a0200ffff120200ffff120102ffff0101
  | 6 => 0x00ffff010100ffff0a0200ffff110200ffffff0200ffff120102ffff0101
  | 7 => 0x00ffff010100ffff0a0200ffff120200ffffff0200ffff1201ffffff0101
  | _ => 0

def rank (i r : Nat) : Nat :=
  if i < 8 ∧ r < 30 then (row i >>> (8*r)) % 256 else 255

def config : Front.Config := ⟨2,3,rank⟩

abbrev Active := config.Extra
abbrev Lane := config.Valid
abbrev Steps := config.Steps

theorem init (x : Nat) (h : config.Extra x) : config.Valid x 0 := by
  have tab : ∀ i : Fin 30, ¬ Matching.Ideal 2 3 i.val → rank 0 i.val ≤ 72 := by
    unfold Matching.Ideal
    decide +kernel
  have he : ¬ Matching.Ideal 2 3 x := h.1
  refine ⟨h, by decide, tab ⟨x%30,by omega⟩ ?_⟩
  change ¬ Matching.Ideal 2 3 (x%30)
  unfold Matching.Ideal at *
  omega

end IMark.Long.Front23
