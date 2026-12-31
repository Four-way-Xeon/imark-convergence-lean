import IMark
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Check the transitive dependencies of all public headline results.
Run after `lake build` with `lake env lean Audit.lean`. -/

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let results := #[
    ``IMark.table_one,
    ``IMark.other_rows,
    ``IMark.no2_24,
    ``IMark.Long.no13,
    ``IMark.Long.lower14,
    ``IMark.Long.lower23,
    ``IMark.Long.value_eq,
    ``IMark.Long.true_bits,
    ``IMark.Long.trace_sound,
    ``IMark.grundy_eq,
    ``IMark.subtract_one,
    ``IMark.two_divisors,
    ``IMark.three_divisors,
    ``IMark.classification,
    ``IMark.classification_two,
    ``IMark.Fast.eval_correct,
    ``IMark.Fast.cache_size,
    ``IMark.fast235,
    ``IMark.subtract_coprime,
    ``IMark.no_coprime_no_convergence,
    ``IMark.Pair.formula,
    ``IMark.Pair.value_eq,
    ``IMark.Pair.losing,
    ``IMark.Pair.unique_four,
    ``IMark.Pair.unrestricted,
    ``IMark.Pair.reply_sound,
    ``IMark.Pair.reply_none,
    ``IMark.sharp23,
    ``IMark.sharp24,
    ``IMark.sharp25,
    ``IMark.sharp34,
    ``IMark.sharp35,
    ``IMark.sharp45,
    ``IMark.sharp235,
    ``IMark.sharp2_23,
    ``IMark.sharp2_34,
    ``IMark.sharp3_23,
    ``IMark.Pair.sharp,
    ``IMark.Pair.witness,
    ``IMark.Bits.sound,
    ``IMark.convergence_of_runBound]
  for name in results do
    let used ← collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
  logInfo m!"Checked {results.size} results. All axiom dependencies are standard."

#print axioms IMark.table_one
#print axioms IMark.other_rows
#print axioms IMark.classification
#print axioms IMark.Pair.formula
#print axioms IMark.Pair.unrestricted
