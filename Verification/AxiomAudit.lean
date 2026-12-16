import ANNS
import Oka
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Audit every exported ANNS or Oka declaration, including definitions and generated auxiliaries.
Only Lean's standard classical foundations are allowed. -/
elab "#audit_anns" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if (`ANNS).isPrefixOf name || (`Oka).isPrefixOf name then acc.push name else acc
  let names := names.qsort Name.lt
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} depends on disallowed axiom {axiomName}"
    logInfo m!"AXIOMS {name}: {axioms}"
  let okaCount := (names.filter fun n => (`Oka).isPrefixOf n).size
  logInfo m!"OKA_AUDIT_OK: {okaCount} Oka declarations; no additional axioms"
  logInfo m!"AUDIT_OK: {names.size - okaCount} ANNS declarations; no additional axioms"

#audit_anns
