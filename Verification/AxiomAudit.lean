import ANNS
import Oka
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Audit ANNS and Oka, including all declarations from the Siegel modules.
The Siegel subtotal is included in the ANNS total.
Only Lean's standard classical foundations are allowed. -/
elab "#audit_anns" : command => do
  let env ← getEnv
  let isSiegel := fun (name : Name) =>
    match env.getModuleIdxFor? name with
    | some i => (`ANNS.ChapterII.Siegel).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  unless env.contains `SiegelMajorant.theorem_II_1_1 &&
      env.contains `SiegelMajorant.theorem_II_1_1_exists do
    throwError "Missing Siegel majorant theorem in the ANNS import"
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if (`ANNS).isPrefixOf name || (`Oka).isPrefixOf name ||
        (`SiegelMajorant).isPrefixOf name || isSiegel name then acc.push name else acc
  let names := names.qsort Name.lt
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} depends on disallowed axiom {axiomName}"
    logInfo m!"AXIOMS {name}: {axioms}"
  let siegelCount := (names.filter isSiegel).size
  if siegelCount == 0 then throwError "No Siegel declarations were audited"
  logInfo m!"SIEGEL_AUDIT_OK: {siegelCount} Siegel declarations; no additional axioms"
  let okaCount := (names.filter fun n => (`Oka).isPrefixOf n).size
  logInfo m!"OKA_AUDIT_OK: {okaCount} Oka declarations; no additional axioms"
  logInfo m!"AUDIT_OK: {names.size - okaCount} ANNS declarations; no additional axioms"

#audit_anns
