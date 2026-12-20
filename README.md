# TransposedParityMds — Formal Verification of Transposed-Parity MDS Array Codes

Lean `v4.35.0-rc2` + Mathlib formalization (`14` definitions, `19` machine-checked theorems) of **Transposed-Parity Maximum Distance Separable (MDS) Array Codes** (`V X + γ P (U X)ᵀ = 0`) and low-bandwidth single-node repair for flat and rack-aware distributed storage geometries (`catid/lynx`), prepared for submission to the [Palomar Registry](https://palomar-registry.org/) via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

## Mathematical Scope, Hypotheses & Production Correspondence

1. **Transposed-Parity MDS Uniqueness (`TransposedParityMds/EigenvalueObstruction.lean`, `TransposedParityMds/MDS.lean`, `4` theorems):**
   Assuming `IsMDSMatrix V` and unit column sums (`HasUnitColSums`) on `V`, `U`, and `P`, any two codewords agreeing outside an erasure set `E` with `|E| ≤ r` are equal:
   - over any finite field `F` when `deg min_F(γ²) = a = 2^k` (`k ≥ 1`) (`transposed_parity_mds_unique_recovery`);
   - over any finite characteristic-`2` field `F` when `deg min_F(γ) = a = 2^k` (`k ≥ 1`) (`transposed_parity_mds_charTwo`);
   - over any base field `F` (finite or infinite) at `a = 2` when `γ² ∉ F` (`transposed_parity_mds_quadratic`).

   Under `V_P = I_r`, `U_P P = I_a`, and `1 - γ² ≠ 0`, `systematic_codeword_iff` gives a necessary-and-sufficient closed-form parity characterization, establishing unique systematic encoding for every data payload.
2. **Rank-One Column-Update Determinant & Conditional Flat Repair (`TransposedParityMds/FlatRepair.lean`, `6` theorems):**
   Proves `det(γ R + w e_gᵀ) = γ^a det(R) + γ^(a-1) det(R^(g ← w))` (`det_smul_add_colOuterBasis`) and its `R = I_a` specialization `γ^(a-1)(γ + w_g)` (`det_smul_one_add_colOuterBasis`). For `U = groupIncidenceMatrix F grp` and `1 ≤ a`, given a foreign-only omission set `S_omit` (`f ∉ S_omit`), an elimination operator `A` annihilating the `S_omit`-columns of `V` with `IsUnit (A * P).det`, and `γ ∉ F`, `flat_single_node_repair_unique` proves unique determination of failed node `X f` from its surviving same-group peers and plane `grp f` of the non-omitted foreign helpers. Separate transcript-volume theorems (`flatRepairVolume_eq_formula`, `flat_T16_repair_bandwidth`, `flat_T8_repair_bandwidth`) evaluate the defined helper read transcript to `(M - 1) + (n - (M + (r - a))) / a` (`139 / 16 = 8.6875` shard-equivalents for `16 × 5` `Flat T16` with `0` omissions, and `67 / 4 = 16.75` for `8 × 10` `Flat T8` with `8` foreign omissions).
3. **Conditional Rack-Aware Repair & 5-Moment Corrupt-Disk Localization (`TransposedParityMds/RackRepair.lean`, `6` theorems):**
   For `U = groupIncidenceMatrix F grp` and `1 ≤ m`, under the weighted evaluation identity `A_Q V`, `rack_single_node_repair_unique` proves failed-node uniqueness when either `IsUnit (A_Q * P).det` and `γ ∉ F`, or `(A_Q * P).det = 0` with invertible target-column replacement and `γ ≠ 0`. `rack_T8_cross_rack_bandwidth_achieves_cutset` proves `7 × 4 / 8 = 7 / (7 - 6 + 1) = 7 / 2 = 3.50` matching the evaluated Chen–Barg Eq. (2) expression. For the moment-shift operator `M = rackShiftMatrix c`, `rackShiftMatrix_nilpotent` proves `M^5 = 0` (exact index `5` when `c ≠ 0`), `rack_error_tag_identity` proves `(x I_8 - M) a(x) = x^4 (e_3 + (λ - c / x) e_7)` for `x ≠ 0`, `rack_five_moment_error_localization` proves isolated localization under nonzero coordinates `x_i ≠ 0`, injective derived tag map `i ↦ λ(grp i) - c / x_i`, and nonzero amplitudes, and `rack_five_moment_corrupt_repair_unique` proves joint uniqueness of `X f` (and unique localization whenever the corruption amplitude is nonzero) under both evaluation identities (`A V`, `A_shift V`), shift compatibility `A_shift P = M A P`, `IsUnit (A * P).det`, `γ ∉ F`, `x_i ≠ 0`, injective derived tags, and matching single-remote-error observations.
4. **Symbolic `GF(256)` Non-Vacuity Witnesses & Production Boundary (`TransposedParityMds/NonVacuity.lean`, `3` theorems):**
   `nonvacuous_flat_T16_64_plus_16`, `nonvacuous_flat_T8_64_plus_16`, and `nonvacuous_rack_T8_64_plus_16` provide symbolic Vandermonde and splitting-field existence proofs over `GaloisField 2 8` (`0` `native_decide`, zero exhaustive field-table enumeration) at `64 + 16` (`n = 80, r = 16`). In `catid/lynx`, shipped profile `230` implements **Flat T16**, whereas **Flat T8** and **Rack T8** (4-moment and 5-moment models) are formal mathematical models; this package does not verify executable C++ SIMD code.

## Repository Structure

- `Challenge.lean` — Self-contained trusted statement surface importing only `Mathlib.*` (`14` definitions, `19` advertised theorems, `0` definition holes).
- `Solution.lean` — Connects every advertised declaration in `Challenge.lean` (`comparator.json`) to its symbolic proof using only `propext`, `Quot.sound`, and `Classical.choice`.
- `AxiomAudit.lean` — Compile-time metaprogramming audit verifying `Challenge`/`Solution` `isDefEq`, `comparator.json`/`formalization.yaml` alignment, `0` definition `sorry`s, full theorem-body scan via `ci.value? (allowOpaque := true)`, standard axioms only, and witness declaration/symbol structure validation.
- `TransposedParityMds/{Defs,EigenvalueObstruction,MDS,FlatRepair,RackRepair,NonVacuity}.lean` — Core definitions and proofs.
- `comparator.json` & `formalization.yaml` — Multi-kernel declaration manifest and `v0.4` metadata.

## Local Verification

```bash
ulimit -n 65536
export PATH="$HOME/.elan/bin:$PATH"
python3 -B scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
ruby test/validate_formalization_test.rb
lake build Challenge TransposedParityMds Solution AxiomAudit
lake env leanchecker TransposedParityMds
lake env leanchecker Solution
lake env leanchecker AxiomAudit
./scripts/verify-comparator.sh
```
