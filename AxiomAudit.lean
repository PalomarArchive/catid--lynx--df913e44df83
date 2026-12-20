module

public meta import Lean
public import Solution

public meta section

/-!
# Compile-Time Axiom, Equivalence & Witness Structure Audit (`AxiomAudit.lean`)

Verifies at compile time across `Challenge`, `Solution`, `comparator.json`, `formalization.yaml`,
and all `TransposedParityMds` modules:
1. `Challenge` (`<= 1,000` physical lines, `<= 102,400` bytes) imports only `Init` / `Mathlib.*`
   and contains `0` definition `sorry`s, custom axioms, opaques, unsafe declarations, or
   compiler-trust reductions.
2. Every one of the `19` advertised public theorems exists as `ConstantInfo.thmInfo` in both
   `Challenge` and `Solution` with identical universe parameters and kernel/meta definitionally
   equal types (`isDefEq`), synchronized with `comparator.json` and `formalization.yaml`, and every
   `Challenge` domain definition (`14` definitions) is definitionally equal to its `Solution`
   counterpart.
3. Transitive axioms (`Lean.collectAxioms`) of all `19` `Solution` theorems lie strictly within
   `{propext, Quot.sound, Classical.choice}`.
4. Full project-module scan across `TransposedParityMds*`, `Solution`, and `AxiomAudit` — scanning
   every constant type **and** every definition/theorem body via `ci.value? (allowOpaque := true)`
   (plus a fail-closed negative self-test on an unadvertised theorem body) — finds `0` custom
   axioms, `0` opaques, `0` unsafe declarations, `0` `sorryAx`, `0` `Lean.ofReduceBool`,
   `0` `Lean.trustCompiler`, and `0` vacuous `True` theorems.
5. Witness declaration and syntactic structure validation: confirms that
   `nonvacuous_flat_T16_64_plus_16`, `nonvacuous_flat_T8_64_plus_16`, and
   `nonvacuous_rack_T8_64_plus_16` are proved existential theorems referencing the expected
   `TransposedParityMds` domain predicates, `GaloisField`, and `Module.finrank` (while semantic
   hypothesis satisfaction is established by their kernel-checked theorem types and proof bodies).
-/

namespace TransposedParityMds.AxiomAudit

open Lean Meta Elab Command

private def advertisedTheorems : List Name := [
  `TransposedParityMds.transposed_parity_mds_unique_recovery,
  `TransposedParityMds.transposed_parity_mds_charTwo,
  `TransposedParityMds.transposed_parity_mds_quadratic,
  `TransposedParityMds.systematic_codeword_iff,
  `TransposedParityMds.det_smul_add_colOuterBasis,
  `TransposedParityMds.det_smul_one_add_colOuterBasis,
  `TransposedParityMds.flat_single_node_repair_unique,
  `TransposedParityMds.flatRepairVolume_eq_formula,
  `TransposedParityMds.flat_T16_repair_bandwidth,
  `TransposedParityMds.flat_T8_repair_bandwidth,
  `TransposedParityMds.rack_single_node_repair_unique,
  `TransposedParityMds.rack_T8_cross_rack_bandwidth_achieves_cutset,
  `TransposedParityMds.rackShiftMatrix_nilpotent,
  `TransposedParityMds.rack_error_tag_identity,
  `TransposedParityMds.rack_five_moment_error_localization,
  `TransposedParityMds.rack_five_moment_corrupt_repair_unique,
  `TransposedParityMds.nonvacuous_flat_T16_64_plus_16,
  `TransposedParityMds.nonvacuous_flat_T8_64_plus_16,
  `TransposedParityMds.nonvacuous_rack_T8_64_plus_16
]

private def nonVacuityWitnesses : List (Name × List Name) := [
  (`TransposedParityMds.nonvacuous_flat_T16_64_plus_16,
   [`GaloisField, `Module.finrank, `TransposedParityMds.IsMDSMatrix,
    `TransposedParityMds.HasUnitColSums, `TransposedParityMds.flatRepairVolume]),
  (`TransposedParityMds.nonvacuous_flat_T8_64_plus_16,
   [`GaloisField, `Module.finrank, `TransposedParityMds.IsMDSMatrix,
    `TransposedParityMds.HasUnitColSums, `TransposedParityMds.flatRepairVolume]),
  (`TransposedParityMds.nonvacuous_rack_T8_64_plus_16,
   [`GaloisField, `Module.finrank, `TransposedParityMds.IsMDSMatrix,
    `TransposedParityMds.HasUnitColSums, `TransposedParityMds.rackCrossRackVolume,
    `TransposedParityMds.rackCheckVec])
]

private def permittedAxioms : List Name := [
  ``propext,
  ``Quot.sound,
  ``Classical.choice
]

private def forbiddenRefs : List Name := [
  ``sorryAx,
  `Lean.ofReduceBool,
  `Lean.trustCompiler
]

private def isProjectModule (m : Name) : Bool :=
  let s := m.toString
  s == "TransposedParityMds" || s.startsWith "TransposedParityMds." ||
  s == "Solution" || s == "AxiomAudit"

private def isAllowedChallengeImport (m : Name) : Bool :=
  let s := m.toString
  s == "Init" || s.startsWith "Init." || s == "Mathlib" || s.startsWith "Mathlib."

private def isExistentialProp (e : Expr) : Bool :=
  e.getAppFn.isConstOf ``Exists

private def countPhysicalLines (s : String) : Nat :=
  let nl := s.foldl (fun acc c => if c == '\n' then acc + 1 else acc) 0
  if !s.isEmpty && !s.endsWith "\n" then nl + 1 else nl

private def extractYamlAlignmentTheorems (yamlText : String) : List Name :=
  yamlText.splitOn "\n" |>.filterMap fun line =>
    match line.splitOn "lean: \"" with
    | [_, rest] =>
      match rest.splitOn "\"" with
      | nameStr :: _ => some nameStr.toName
      | [] => none
    | _ => none

private def auditConstantClean (mName : Name) (ci : ConstantInfo) : CommandElabM Bool := do
  match ci with
  | .axiomInfo _ =>
    throwError "AxiomAudit: forbidden custom axiom '{ci.name}' in '{mName}'"
  | .opaqueInfo _ =>
    throwError "AxiomAudit: forbidden opaque '{ci.name}' in '{mName}'"
  | .thmInfo tv =>
    if tv.type.isConstOf ``True then
      throwError "AxiomAudit: vacuous True theorem '{ci.name}' in '{mName}'"
  | _ => pure ()
  if ci.isUnsafe then
    throwError "AxiomAudit: unsafe declaration '{ci.name}' in '{mName}'"
  for u in ci.type.getUsedConstants do
    if forbiddenRefs.contains u then
      throwError "AxiomAudit: forbidden constant '{u}' in type of '{ci.name}' ('{mName}')"
  if let some v := ci.value? (allowOpaque := true) then
    for u in v.getUsedConstants do
      if forbiddenRefs.contains u then
        throwError "AxiomAudit: forbidden constant '{u}' in body of '{ci.name}' ('{mName}')"
    return (ci matches .thmInfo _)
  else
    if ci matches .thmInfo _ then
      throwError "AxiomAudit: missing theorem body for '{ci.name}' in '{mName}'"
    return false

/-- Fail-closed audit of a single `Challenge` constant:
    - rejects custom axioms, opaques, unsafe declarations, and definition `sorry`s;
    - requires every internal/auxiliary theorem in `Challenge` to be sorry-free and `isDefEq` to `Solution`;
    - rejects any non-internal public `Challenge` theorem absent from `advertisedTheorems`;
    - requires every `Challenge` definition to be `isDefEq` (type and body) to `Solution`. -/
private def auditChallengeConstant (envSol : Environment) (ci : ConstantInfo) : CommandElabM Bool := do
  match ci with
  | .axiomInfo _ =>
    throwError "AxiomAudit: Challenge contains custom axiom '{ci.name}'"
  | .opaqueInfo _ =>
    throwError "AxiomAudit: Challenge contains opaque '{ci.name}'"
  | .thmInfo tv =>
    for u in ci.type.getUsedConstants do
      if forbiddenRefs.contains u then
        throwError "AxiomAudit: Challenge theorem '{ci.name}' has forbidden '{u}' in type"
    if ci.name.isInternalDetail then
      for u in tv.value.getUsedConstants do
        if forbiddenRefs.contains u then
          throwError "AxiomAudit: internal Challenge theorem '{ci.name}' uses forbidden '{u}'"
      let some (ConstantInfo.thmInfo tvSolAux) := envSol.find? ci.name
        | throwError "AxiomAudit: auxiliary Challenge theorem '{ci.name}' missing in Solution"
      let (eqAux, _) ← liftIO ((Meta.isDefEq tv.type tvSolAux.type).run' |>.toIO { fileName := "AxiomAudit", fileMap := default } { env := envSol })
      if !eqAux then
        throwError "AxiomAudit: auxiliary Challenge theorem '{ci.name}' failed isDefEq"
    else if !advertisedTheorems.contains ci.name then
      throwError "AxiomAudit: Challenge declares unadvertised theorem '{ci.name}'"
    return false
  | _ =>
    if ci.isUnsafe then
      throwError "AxiomAudit: Challenge declaration '{ci.name}' is unsafe"
    for u in ci.type.getUsedConstants do
      if forbiddenRefs.contains u then
        throwError "AxiomAudit: Challenge definition '{ci.name}' has forbidden '{u}' in type"
    if let some v := ci.value? (allowOpaque := true) then
      for u in v.getUsedConstants do
        if forbiddenRefs.contains u then
          throwError "AxiomAudit: Challenge definition '{ci.name}' uses forbidden '{u}' (definition sorry!)"
    if let .defnInfo dvChal := ci then
      let some (ConstantInfo.defnInfo dvSol) := envSol.find? ci.name
        | throwError "AxiomAudit: Challenge definition '{ci.name}' missing as defnInfo in Solution"
      if dvChal.levelParams != dvSol.levelParams then
        throwError "AxiomAudit: universe parameter mismatch on definition '{ci.name}'"
      let (eqType, _) ← liftIO ((Meta.isDefEq dvChal.type dvSol.type).run' |>.toIO { fileName := "AxiomAudit", fileMap := default } { env := envSol })
      let (eqVal, _)  ← liftIO ((Meta.isDefEq dvChal.value dvSol.value).run' |>.toIO { fileName := "AxiomAudit", fileMap := default } { env := envSol })
      if !eqType || !eqVal then
        throwError "AxiomAudit: Challenge/Solution definition '{ci.name}' failed isDefEq"
      return true
    return false

elab "#run_transposed_parity_axiom_audit" : command => do
  if advertisedTheorems.length != 19 || advertisedTheorems.eraseDups.length != 19 then
    throwError "AxiomAudit: expected 19 unique advertised theorems"

  -- Self-test (P1-4): ensure `auditConstantClean` rejects forbidden refs inside an unadvertised `.thmInfo` body!
  let fakeBadThm : ConstantInfo := .thmInfo {
    name := `_AxiomAuditSelfTest.badHelper
    levelParams := []
    type := mkConst ``False
    value := mkConst `Lean.ofReduceBool
    all := [`_AxiomAuditSelfTest.badHelper]
  }
  let caughtBad ← try
      let _ ← auditConstantClean `_SelfTest fakeBadThm
      pure false
    catch _ =>
      pure true
  if !caughtBad then
    throwError "AxiomAudit self-test FAILED: auditConstantClean did not inspect theorem body!"

  -- Challenge file size & manifest sync
  let challBytes ← liftIO (IO.FS.readBinFile "Challenge.lean")
  let challText ← liftIO (IO.FS.readFile "Challenge.lean")
  let challLines := countPhysicalLines challText
  if challLines > 1000 || challBytes.size > 102400 then
    throwError "AxiomAudit: Challenge.lean ({challLines} lines, {challBytes.size} B) exceeds 1000 lines / 102400 B"

  let compRaw ← liftIO (IO.FS.readFile "comparator.json")
  let .ok compJson := Json.parse compRaw
    | throwError "AxiomAudit: invalid comparator.json"
  let .ok compArr := compJson.getObjValAs? (Array String) "theorem_names"
    | throwError "AxiomAudit: missing theorem_names in comparator.json"
  if compArr.toList.map String.toName != advertisedTheorems then
    throwError "AxiomAudit: comparator.json theorem_names mismatch"

  let yamlRaw ← liftIO (IO.FS.readFile "formalization.yaml")
  if extractYamlAlignmentTheorems yamlRaw != advertisedTheorems then
    throwError "AxiomAudit: formalization.yaml alignment statements mismatch"

  Lean.initSearchPath (← Lean.findSysroot)
  let envSol  ← liftIO (Lean.importModules #[{ module := `Solution, importAll := true }] {})
  let envChal ← liftIO (Lean.importModules #[{ module := `Challenge, importAll := true }] {})

  -- 1. Verify Challenge direct imports and Challenge-local declarations (0 definition sorrys)
  let some chalIdx := envChal.header.moduleNames.findIdx? (· == `Challenge)
    | throwError "AxiomAudit: Challenge module missing from imported Challenge environment"
  let chalModData := envChal.header.moduleData[chalIdx]!
  for imp in chalModData.imports do
    if !isAllowedChallengeImport imp.module then
      throwError "AxiomAudit: Challenge imports disallowed module '{imp.module}'"

  -- Self-test (R2 P0-1): ensure `auditChallengeConstant` rejects an unadvertised public `Challenge` theorem containing `sorry`!
  let fakeUnlistedChalThm : ConstantInfo := .thmInfo {
    name := `TransposedParityMds.R2Unlisted
    levelParams := []
    type := mkConst ``False
    value := mkConst ``sorryAx
    all := [`TransposedParityMds.R2Unlisted]
  }
  let caughtUnlistedChal ← try
      let _ ← auditChallengeConstant envSol fakeUnlistedChalThm
      pure false
    catch _ =>
      pure true
  if !caughtUnlistedChal then
    throwError "AxiomAudit self-test FAILED: auditChallengeConstant did not reject unadvertised Challenge theorem!"

  let mut chalDefsChecked : Nat := 0
  for ci in chalModData.constants do
    if (← auditChallengeConstant envSol ci) then
      chalDefsChecked := chalDefsChecked + 1

  -- 2. Verify all 19 advertised theorems: Challenge <-> Solution isDefEq + transitive axioms
  for thm in advertisedTheorems do
    let some (ConstantInfo.thmInfo tvChal) := envChal.find? thm
      | throwError "AxiomAudit: advertised theorem '{thm}' missing as thmInfo in Challenge"
    let some (ConstantInfo.thmInfo tvSol) := envSol.find? thm
      | throwError "AxiomAudit: advertised theorem '{thm}' missing as thmInfo in Solution"
    if tvSol.type.isConstOf ``True then
      throwError "AxiomAudit: Solution theorem '{thm}' has vacuous True type"
    if tvChal.levelParams != tvSol.levelParams then
      throwError "AxiomAudit: universe parameter mismatch between Challenge and Solution on '{thm}'"
    let (eqThm, _) ← liftIO ((Meta.isDefEq tvChal.type tvSol.type).run' |>.toIO { fileName := "AxiomAudit", fileMap := default } { env := envSol })
    if !eqThm then
      throwError "AxiomAudit: Challenge and Solution types are NOT isDefEq for '{thm}'"
    let (axs, _) ← liftIO (((Lean.collectAxioms thm : CoreM (Array Name))).toIO { fileName := "AxiomAudit", fileMap := default } { env := envSol })
    for ax in axs do
      if !permittedAxioms.contains ax then
        throwError "AxiomAudit: theorem '{thm}' depends on unpermitted axiom '{ax}'"

  -- 3. Witness declaration and syntactic domain-symbol structure validation (P2-1)
  for (wName, reqSyms) in nonVacuityWitnesses do
    let some (ConstantInfo.thmInfo wv) := envSol.find? wName
      | throwError "AxiomAudit: missing non-vacuity witness '{wName}'"
    if !isExistentialProp wv.type then
      throwError "AxiomAudit: non-vacuity witness '{wName}' must be an existential proposition"
    let usedType := wv.type.getUsedConstants
    for req in reqSyms do
      if !usedType.contains req then
        throwError "AxiomAudit: non-vacuity witness '{wName}' missing required domain symbol '{req}'"

  -- 4. Scan all project modules in Solution + AxiomAudit (including all theorem bodies!)
  let modNames := envSol.header.moduleNames
  let modData  := envSol.header.moduleData
  let mut scannedMods : Nat := 0
  let mut scannedThmBodies : Nat := 0
  for idx in [:modNames.size] do
    let mName := modNames[idx]!
    if isProjectModule mName then
      scannedMods := scannedMods + 1
      for ci in modData[idx]!.constants do
        if (← auditConstantClean mName ci) then
          scannedThmBodies := scannedThmBodies + 1
  let envSelf ← getEnv
  for (_, ci) in envSelf.constants.map₂.toList do
    if (← auditConstantClean `AxiomAudit ci) then
      scannedThmBodies := scannedThmBodies + 1
  if scannedMods < 8 then
    throwError "AxiomAudit: expected >= 8 project modules scanned, got {scannedMods}"
  if scannedThmBodies < 190 then
    throwError "AxiomAudit: expected >= 190 theorem bodies scanned with allowOpaque := true, got {scannedThmBodies}"

  logInfo m!"AxiomAudit PASS: 19/19 theorems isDefEq (Challenge == Solution, JSON/YAML synced), {chalDefsChecked} Challenge defs sorry-free & isDefEq, 3/3 GF(256) witness declarations structurally validated, {scannedMods} project modules & {scannedThmBodies} theorem bodies scanned (axioms <= \{propext, Quot.sound, Classical.choice}, 0 sorryAx/ofReduceBool/trustCompiler)."

#run_transposed_parity_axiom_audit

end TransposedParityMds.AxiomAudit
