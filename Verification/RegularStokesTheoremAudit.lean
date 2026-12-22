import ANNS.ChapterIII.RegularStokesTheorem
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.RegularIntegration.theorem_2_96
#print axioms ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.eq_integral
#print axioms ANNS.ChapterIII.RegularIntegration.Param.stokes
#print axioms ANNS.ChapterIII.RegularIntegration.Param.cutoff_integral
#print axioms ANNS.ChapterIII.RegularIntegration.singular_null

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
  checkReferences `ANNS.ChapterIII.RegularIntegration.theorem_2_96
    [`ANNS.ChapterIII.RegularIntegration.regular_integral,`ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.unique,`ANNS.ChapterIII.RegularIntegration.Param.current_closed,`ANNS.ChapterIII.RegularIntegration.Param.measure_coefficients,`ANNS.ChapterIII.RegularIntegration.Param.current_positive,`ANNS.ChapterIII.RegularIntegration.integral_formula] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.eq_integral
    [`ANNS.ChapterIII.RegularIntegration.formula_iff,`ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.computes] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.stokes
    [`ANNS.ChapterIII.RegularIntegration.Removes.compact,`ANNS.ChapterIII.RegularIntegration.Param.stokes_away,`ANNS.ChapterIII.RegularIntegration.Param.cutoff_integral,`ANNS.ChapterIII.RegularIntegration.small_balls,`ANNS.ChapterIII.RegularIntegration.singular_null] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.cutoff_integral
    [`ANNS.ChapterIII.RegularIntegration.Param.weighted_cost,`ANNS.ChapterIII.RegularIntegration.Zone.Balls.mask_bound,`ANNS.ChapterIII.RegularIntegration.Param.majorant_current] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.singular_null
    [`ANNS.ChapterIII.RegularIntegration.image_dim,`ANNS.ChapterIII.RegularIntegration.singular_drop] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
