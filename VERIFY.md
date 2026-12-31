# Reproducing the checks

Use the exact version pinned in [lean-toolchain](lean-toolchain). The project needs Lean 4.37.1, its standard library and Lake, all in the same distribution. There is no Mathlib download. The compiler extension in [Generate.lean](IMark/Generate.lean) computes candidate numerals for the finite witnesses. The proofs check those numerals with `decide +kernel`.

## Build from a fresh checkout

With [elan](https://lean-lang.org/install/) available, run these commands in PowerShell 7. The first two commands are only for a new checkout.

```powershell
git clone https://github.com/Four-way-Xeon/imark-convergence-lean.git
Set-Location -LiteralPath '.\imark-convergence-lean'
lake build
lake env lean Audit.lean
lake env leanchecker IMark --verbose
lake env lean --run Demo.lean
lake env lean --run Tests.lean
lake env lean --run Demo.lean 235 1000000000000000000
```

`lake build` checks the proofs. [Audit.lean](Audit.lean) walks the transitive axiom dependencies of the headline declarations and fails if any are outside `propext`, `Classical.choice` and `Quot.sound`. The aggregate theorem `IMark.table_one` includes all eleven results. `leanchecker` replays the declarations using Lean's own kernel. The demo is optional and is not a proof step.

The [game](IMark/Game.lean), [seed convention](IMark/Classification.lean), [two-subtraction rules](IMark/PairFormula.lean) and [legal pairs](IMark/PairSync.lean) are the definitions to examine when checking mathematical scope. For the off-by-one convention see `PaperBound.tail` and `sharp_of_witness`.

## Cross-check an export

The following optional check uses PowerShell 7.4 or newer, where redirecting native output preserves the byte stream. Run it from the project root after the build. The export is a derived file under the ignored `.lake` directory. The bundled executables may vary across platforms.

```powershell
$targets = @(
    'IMark.table_one', 'IMark.grundy_eq', 'IMark.subtract_one',
    'IMark.two_divisors', 'IMark.three_divisors', 'IMark.classification',
    'IMark.subtract_coprime', 'IMark.no_coprime_no_convergence',
    'IMark.Pair.formula', 'IMark.Pair.value_eq', 'IMark.Pair.losing',
    'IMark.Pair.unique_four', 'IMark.Pair.unrestricted',
    'IMark.Pair.reply_sound', 'IMark.Pair.reply_none',
    'IMark.classification_two', 'IMark.Fast.eval_correct',
    'IMark.Fast.cache_size', 'IMark.fast235',
    'IMark.other_rows', 'IMark.Long.value_eq'
)
lake env leanexport IMark -- @targets > .lake/imark.ndjson
lake env leanchecker-paranoid --from-export .lake/imark.ndjson
lake env con-ron --jobs=1 .lake/imark.ndjson
lake env con-leche .lake/imark.ndjson
```

To check the same declarations with `nanoda` and a strict axiom list, continue in PowerShell.

```powershell
@{
    use_stdin = $false
    export_file_path = '.lake/imark.ndjson'
    permitted_axioms = @('propext', 'Classical.choice', 'Quot.sound')
    unpermitted_axiom_hard_error = $true
    num_threads = 4
    nat_extension = $true
    string_extension = $true
} | ConvertTo-Json | Set-Content -LiteralPath '.lake/nanoda.json' -Encoding utf8NoBOM
lake env nanoda_bin .lake/nanoda.json
$LASTEXITCODE
```

A successful process returns exit code 0. As a negative control, an empty `permitted_axioms` list should make `nanoda` reject the export. Cross-checking an export is useful for verifying proof terms independently of the elaborator. It cannot establish originality or replace review of the definitions.

## Reader's guide

The [Chinese PDF](paper/guide.zh.pdf) is optional. Its [source](paper/guide.zh.typ) uses Typst 0.15.1 and the Noto Sans SC font. The proof does not depend on these tools. From the repository root, compile it with the following command.

```powershell
typst compile --root . --creation-timestamp 1798675200 paper/guide.zh.typ paper/guide.zh.pdf
```
