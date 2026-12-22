import ANNS.ChapterIII.OhsawaHartogsTheorem
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.theorem_2_192
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.vanishing_2_192
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.compact_solve
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.OutsideEquations.boundary
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.weak_primitive
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.flat_inequality

private def checkReferences (src : Name) (needed avoided : List Name) : CommandElabM Unit := do
  let kernel := (← getEnv).toKernelEnv
  let mut pending := #[src]
  let mut seen : Std.HashSet Name := {}
  let mut i := 0
  while i < pending.size do
    let k := pending[i]!
    i := i+1
    if seen.contains k then continue
    seen := seen.insert k
    let some v := kernel.find? k | throwError "unknown declaration {k}"
    if let .axiomInfo _ := v then
      unless [`propext,`Classical.choice,`Quot.sound].contains k do
        throwError "unexpected axiom {k} in {src}"
    for n in v.type.getUsedConstants do
      if !seen.contains n then pending := pending.push n
    let more := match v with
      | .defnInfo a => a.value.getUsedConstants
      | .thmInfo a => a.value.getUsedConstants
      | .opaqueInfo a => a.value.getUsedConstants
      | .inductInfo a => a.ctors.toArray
      | _ => #[]
    for n in more do
      if !seen.contains n then pending := pending.push n
  for n in needed do
    unless seen.contains n do throwError "{src} does not use {n}"
  for n in avoided do
    if seen.contains n then throwError "{src} depends on {n}"
  logInfo m!"SOURCE_OK {src} reachable={seen.size} required={needed} excluded={avoided}"

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.theorem_2_192
    [`ANNS.ChapterIII.Ohsawa.Hartogs.primitives_from_boundary,`ANNS.ChapterIII.Ohsawa.Hartogs.extension_of_compact_primitives,`ANNS.ChapterIII.Ohsawa.Hartogs.geometry,`ANNS.ChapterIII.Ohsawa.Hartogs.compact_solve,`ANNS.ChapterIII.Ohsawa.Hartogs.OutsideEquations.boundary] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.vanishing_2_192
    [`ANNS.ChapterIII.Ohsawa.Hartogs.compact_criterion,`ANNS.ChapterIII.Ohsawa.Hartogs.primitives_from_boundary] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.compact_solve
    [`ANNS.ChapterIII.Ohsawa.Hartogs.minimal_solution,`ANNS.ChapterIII.Ohsawa.Hartogs.compact_through_minimal,`ANNS.ChapterIII.Ohsawa.Hartogs.extend_solution,`ANNS.ChapterIII.Ohsawa.Hartogs.OutsideEquations.support,`ANNS.ChapterIII.Ohsawa.Hartogs.ExtendedField.compact_of_part] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.OutsideEquations.boundary
    [`ANNS.ChapterIII.Ohsawa.Hartogs.part_identity,`ANNS.ChapterIII.Ohsawa.Hartogs.Signed.exterior] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.weak_primitive
    [`ANNS.ChapterIII.Ohsawa.Hartogs.flat_inequality,`ANNS.ChapterIII.Ohsawa.Hartogs.oppositeTest,`ANNS.ChapterIII.Ohsawa.Hartogs.flat_exact] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.flat_inequality
    [`ANNS.ChapterIII.Ohsawa.Hartogs.dual_inequality,`ANNS.ChapterIII.Ohsawa.Hartogs.flat_exact,`ANNS.ChapterIII.Ohsawa.exercise_2_193_ii] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
