import IMark.Research.SparsePacked

/-!
# Two reversed observations at a mixed power and its triple

The two witnesses share a directed acyclic graph of true quotient
windows. Each individual window is checked by its own kernel declaration.
Only the small formulas below and the generator are stored as source.
-/

namespace IMark.Long.Sparse

def rayCenter : Nat := 5 * 2^63 * 3^92

def rayStart : Nat := rayCenter - 2204474

def tripleStart : Nat := 3 * rayCenter - 2300981

theorem ray_start_eq : rayStart = 3622556480066434840287742887999577061776673106755990294508756166 := by
  decide +kernel

theorem triple_start_eq : tripleStart = 10867669440199304520863228663998731185330019320267970883530580939 := by
  decide +kernel

theorem ray_end_eq : rayStart + 3149505 = rayCenter + 945031 := by decide +kernel

theorem triple_end_eq : tripleStart + 3926100 = 3 * rayCenter + 1625119 := by decide +kernel

set_option Elab.async false in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000000 in
private theorem both :
    Flip23 rayStart 3149506 1601 ∧ Flip23 tripleStart 3926101 515 := by
  rw [ray_start_eq,triple_start_eq]
  exact packed_pair%
    3622556480066434840287742887999577061776673106755990294508756166 3149506
    10867669440199304520863228663998731185330019320267970883530580939 3926101

theorem ray23 : Flip23 rayStart 3149506 1601 := both.1

theorem triple23 : Flip23 tripleStart 3926101 515 := both.2

end IMark.Long.Sparse
