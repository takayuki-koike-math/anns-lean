import ANNS.ChapterIII.OhsawaHartogsEstimates
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.exercise_from_192
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.exercise_2_193_i
#print axioms ANNS.ChapterIII.Ohsawa.exercise_2_193_ii
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.geometric_estimates
#print axioms ANNS.ChapterIII.Ohsawa.Hartogs.extension_of_compact_primitives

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
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.exercise_from_192
    [`ANNS.ChapterIII.Ohsawa.Hartogs.exercise_2_193,`ANNS.ChapterIII.Ohsawa.Hartogs.Equation.metric,`ANNS.ChapterIII.Ohsawa.Hartogs.Equation.end_trace,`ANNS.ChapterIII.Ohsawa.Hartogs.exercise_2_193_i,`ANNS.ChapterIII.Ohsawa.exercise_2_193_ii] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.exercise_2_193_i
    [`ANNS.ChapterIII.Ohsawa.Hartogs.trace_immersion,`ANNS.ChapterIII.Ohsawa.Hartogs.trace_comp] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.exercise_2_193_ii
    [`ANNS.ChapterIII.Ohsawa.flat_top,`ANNS.ChapterIII.Ohsawa.solve_top_comparison] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.geometric_estimates
    [`ANNS.ChapterIII.Ohsawa.Hartogs.Equation.perturb,`ANNS.ChapterIII.Ohsawa.Hartogs.top_estimate,`ANNS.ChapterIII.Ohsawa.Hartogs.Equation.boundary_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.Hartogs.extension_of_compact_primitives
    [`ANNS.ChapterIII.Ohsawa.Hartogs.compact_criterion,`ANNS.ChapterIII.Ohsawa.Hartogs.from_vanishing,`ANNS.ChapterIII.Ohsawa.Hartogs.AtInfinity.extension] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
