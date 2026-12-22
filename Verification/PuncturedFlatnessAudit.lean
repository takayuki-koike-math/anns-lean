import ANNS.ChapterIII.PuncturedFlatness
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Kazama.Suspension.Punctured.both_of_norm
#print axioms ANNS.ChapterIII.Kazama.Suspension.Punctured.flat_iff_cast
#print axioms ANNS.ChapterIII.Kazama.Suspension.Punctured.no_potential
#print axioms ANNS.ChapterIII.Kazama.Suspension.Punctured.phase_criterion
#print axioms ANNS.ChapterIII.Kazama.Suspension.Punctured.pluri_iff_bound
#print axioms ANNS.ChapterIII.Kazama.Suspension.Punctured.potential_of_bound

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
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.Punctured.both_of_norm
    [`ANNS.ChapterIII.Kazama.Suspension.Punctured.both,`ANNS.ChapterIII.Kazama.Suspension.Punctured.double_iff,`ANNS.ChapterIII.Kazama.Suspension.Punctured.flat_iff,`ANNS.ChapterIII.Kazama.Suspension.Punctured.potential_iff_bound,`ANNS.ChapterIII.Kazama.Suspension.Punctured.pluri_iff_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.Punctured.flat_iff_cast
    [`ANNS.ChapterIII.Kazama.Suspension.Punctured.flat_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.Flatness.proposition_2_131] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.Punctured.no_potential
    [`ANNS.ChapterIII.Kazama.Suspension.Punctured.potential_iff_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.Punctured.phase_criterion
    [`ANNS.ChapterIII.Kazama.Suspension.Punctured.potential_iff_pluri] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.Punctured.pluri_iff_bound
    [] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.Punctured.potential_of_bound
    [] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
