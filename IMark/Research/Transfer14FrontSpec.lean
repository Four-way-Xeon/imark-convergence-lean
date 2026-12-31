import IMark.Research.Transfer14FrontCommon

/-!
# A finite potential for extra zeros

The ordinary residues in the first starred game are 1 and 4 modulo
five. An extra zero is a zero on any of the three remaining classes.
The potential uses one byte per residue. The least significant byte
is the value at residue zero. A byte of 255 disables a state.
-/

namespace IMark.Long.Front14

private def row : Nat → Nat
  | 0 => 0xff3337ff2fff1e37ff28ff1e3fff28ff1d3fff2eff1e48ff2eff212fff28
  | 1 => 0xff2b28ff1fff1828ff20ff1830ff20ff1830ff20ff1838ff20ff1720ff20
  | 2 => 0xff2421ff19ff112aff18ff1029ff19ff1029ff18ff1032ff19ff1119ff19
  | 3 => 0xff241aff11ff0a22ff11ff0922ff11ff0922ff11ff092aff12ff0a12ff11
  | 4 => 0xffff12ff0aff021bff0aff021bff0aff011bff0aff0223ff0bff030bff0a
  | 5 => 0xffff0bff02ff001bff03ff0013ff02ff0013ff03ff0024ff03ff0003ff03
  | 6 => 0xffff11ff09ff00ffff01ff0012ff02ff0012ff01ff00ffff02ff0009ff02
  | 7 => 0xffff12ff0aff00ffff00ff00ffff0aff00ffff01ff00ffff01ff0011ff01
  | _ => 0

def rank (u r : Nat) :=
  if u < 8 ∧ r < 30 then (row u >>> (8*r)) % 256 else 255

def config : Front.Config := ⟨1,4,rank⟩

abbrev Active := config.Extra
abbrev Lane := config.Valid
abbrev Steps := config.Steps

theorem init (x : Nat) (h : config.Extra x) : config.Valid x 0 := by
  have tab : ∀ i : Fin 30, ¬ Matching.Ideal 1 4 i.val → rank 0 i.val ≤ 72 := by
    unfold Matching.Ideal
    decide +kernel
  have he : ¬ Matching.Ideal 1 4 x := h.1
  refine ⟨h, by decide, tab ⟨x%30,by omega⟩ ?_⟩
  change ¬ Matching.Ideal 1 4 (x%30)
  unfold Matching.Ideal at *
  omega

end IMark.Long.Front14
