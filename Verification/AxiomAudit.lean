import ANNS
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Audit every exported ANNS declaration, including definitions and generated auxiliaries.
Only Lean's standard classical foundations are allowed. -/
elab "#audit_anns" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if (`ANNS).isPrefixOf name then acc.push name else acc
  let names := names.qsort Name.lt
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "{name} depends on disallowed axiom {axiomName}"
    logInfo m!"AXIOMS {name}: {axioms}"
  logInfo m!"AUDIT_OK: {names.size} ANNS declarations; no additional axioms"

#audit_anns
