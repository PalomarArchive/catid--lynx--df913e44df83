# Contributing to TransposedParityMds

1. Keep `Challenge.lean` as a concise, self-contained human-auditable statement
   surface importing only `Mathlib.*` (`<= 1,000` physical lines, `<= 102,400`
   bytes). Every advertised theorem in `Challenge.lean` remains statement-only
   (`by sorry`), while its complete proof lives under `TransposedParityMds/` and
   is re-exported through `TransposedParityMds.lean` and `Solution.lean`.
2. Keep all `14` public definitions in `TransposedParityMds/Defs.lean`
   definitionally identical to their counterparts in `Challenge.lean`, and
   ensure `comparator.json` and `formalization.yaml` list all `19` advertised
   theorems in identical order with `definition_names: []` and
   `permitted_axioms: ["propext", "Quot.sound", "Classical.choice"]`.
3. Do not introduce `sorry` outside `Challenge.lean`, custom axioms, or
   `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`).
   `AxiomAudit.lean` enforces this at compile time across all theorem bodies via
   `ci.value? (allowOpaque := true)`.
4. Keep `formalization.yaml` synchronized with `Challenge.lean` and
   `comparator.json` under the `v0.4` schema (`project.license: "Apache-2.0"`
   matching `LICENSE`), and verify it with
   `ruby scripts/validate-formalization.rb formalization.yaml` and
   `ruby test/validate_formalization_test.rb`.
5. If Lean or Mathlib dependencies change, run `lake update` and
   `(cd docbuild && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update)` and commit both
   `lake-manifest.json` files.
6. Before opening a pull request or updating a `palomar/*` publication branch,
   run:
   - `python3 -B scripts/check-lean-sources.py`
   - `ruby scripts/validate-formalization.rb formalization.yaml`
   - `lake build Challenge TransposedParityMds Solution AxiomAudit`
   - `lake env leanchecker Solution`
   - `lake env leanchecker AxiomAudit`
   - `(cd docbuild && lake build TransposedParityMds:docs)`
   - `./scripts/verify-comparator.sh`

## Module system and file sizes

Every regular `.lean` source file in the submitted repository must use Lean's
module system and contain at most **10,000 physical lines**. This includes
Challenge, Solution, AxiomAudit, unused source files, generated certificates,
contained projects, and local path dependencies. Ordinary comments may precede
the `module` header; module documentation belongs after it. Blank and comment
lines count. LF and CRLF each delimit one line; an unterminated final line
counts, and a final newline does not add an empty line.

Lake configuration files named `lakefile.lean` are exempt from the module
header requirement, but still have the 10,000-line cap. Files below `.git` or
`.lake` are excluded; submitted `.lean` symbolic links are rejected so a link
cannot hide an oversized source file. The Challenge limits of **1,000 lines and
100 KiB (`102,400` bytes)** also apply.
