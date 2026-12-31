import IMark.Research.OddMassTable1
import IMark.Research.OddMassTable2
import IMark.Research.OddMassTable3
import IMark.Research.OddMassTable4
import IMark.Research.OddMassTable5
import IMark.Research.OddMassTable6
import IMark.Research.OddMassTable7

/-!
# The complete list of local exclusions
-/

namespace IMark.Long.OddMass

open Tables

def rules : List Rule := [
  ban0,ban1,ban2,ban3,ban4,ban5,ban6,ban7,
  ban8,ban9,ban10,ban11,ban12,ban13,ban14,ban15,
  ban16,ban17,ban18,ban19,ban20,ban21,ban22,ban23,
  ban24,ban25,ban26,ban27,ban28,ban29,ban30,ban31,
  ban32,ban33,ban34,ban35,ban36,ban37,ban38,ban39,
  ban40]

set_option maxRecDepth 4096 in
theorem all_valid : ∀ R ∈ rules, Check.Valid R := by
  intro R h
  simp only [rules,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|h
  · exact valid0
  rcases h with rfl|h
  · exact valid1
  rcases h with rfl|h
  · exact valid2
  rcases h with rfl|h
  · exact valid3
  rcases h with rfl|h
  · exact valid4
  rcases h with rfl|h
  · exact valid5
  rcases h with rfl|h
  · exact valid6
  rcases h with rfl|h
  · exact valid7
  rcases h with rfl|h
  · exact valid8
  rcases h with rfl|h
  · exact valid9
  rcases h with rfl|h
  · exact valid10
  rcases h with rfl|h
  · exact valid11
  rcases h with rfl|h
  · exact valid12
  rcases h with rfl|h
  · exact valid13
  rcases h with rfl|h
  · exact valid14
  rcases h with rfl|h
  · exact valid15
  rcases h with rfl|h
  · exact valid16
  rcases h with rfl|h
  · exact valid17
  rcases h with rfl|h
  · exact valid18
  rcases h with rfl|h
  · exact valid19
  rcases h with rfl|h
  · exact valid20
  rcases h with rfl|h
  · exact valid21
  rcases h with rfl|h
  · exact valid22
  rcases h with rfl|h
  · exact valid23
  rcases h with rfl|h
  · exact valid24
  rcases h with rfl|h
  · exact valid25
  rcases h with rfl|h
  · exact valid26
  rcases h with rfl|h
  · exact valid27
  rcases h with rfl|h
  · exact valid28
  rcases h with rfl|h
  · exact valid29
  rcases h with rfl|h
  · exact valid30
  rcases h with rfl|h
  · exact valid31
  rcases h with rfl|h
  · exact valid32
  rcases h with rfl|h
  · exact valid33
  rcases h with rfl|h
  · exact valid34
  rcases h with rfl|h
  · exact valid35
  rcases h with rfl|h
  · exact valid36
  rcases h with rfl|h
  · exact valid37
  rcases h with rfl|h
  · exact valid38
  rcases h with rfl|h
  · exact valid39
  subst R
  exact valid40

end IMark.Long.OddMass
