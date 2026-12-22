import ANNS.ChapterIII.RegularIntegration
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.RegularIntegration.Param.computes
#print axioms ANNS.ChapterIII.RegularIntegration.Param.absolute_convergence
#print axioms ANNS.ChapterIII.RegularIntegration.Param.uniform_variation
#print axioms ANNS.ChapterIII.RegularIntegration.Param.current_type
#print axioms ANNS.ChapterIII.RegularIntegration.Param.current_weak
#print axioms ANNS.ChapterIII.RegularIntegration.Param.measure_coefficients
#print axioms ANNS.ChapterIII.RegularIntegration.Param.order_zero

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
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.computes
    [`ANNS.ChapterIII.RegularIntegration.Param.absolute_convergence,`ANNS.ChapterIII.RegularIntegration.Param.sum_independent,`ANNS.ChapterIII.RegularIntegration.Param.continuous_integral,`ANNS.ChapterIII.RegularIntegration.Param.weak_convergence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.absolute_convergence
    [`ANNS.ChapterIII.RegularIntegration.Weights.convergence,`ANNS.ChapterIII.RegularIntegration.Weights.volume_bound,`ANNS.ChapterIII.RegularIntegration.control_at,`ANNS.ChapterIII.RegularIntegration.projections,`ANNS.ChapterIII.RegularIntegration.moving_bound,`ANNS.ChapterIII.RegularIntegration.Control.total_mass,`ANNS.ChapterIII.RegularIntegration.Sheet.area] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.uniform_variation
    [`ANNS.ChapterIII.RegularIntegration.Weights.variation_bound,`ANNS.ChapterIII.RegularIntegration.Weights.local_majorant,`ANNS.ChapterIII.RegularIntegration.Control.total_mass] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.current_type
    [`ANNS.ChapterIII.RegularIntegration.Param.current_other_type,`ANNS.ChapterIII.RegularIntegration.Param.current_sum] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.current_weak
    [`ANNS.ChapterIII.RegularIntegration.Param.current_nonnegative,`ANNS.ChapterIII.RegularIntegration.Param.current_sum] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.measure_coefficients
    [`ANNS.ChapterIII.RegularIntegration.weighted_series,`ANNS.ChapterIII.RegularIntegration.Param.absolute_convergence,`ANNS.ChapterIII.RegularIntegration.Param.density_mul] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.order_zero
    [`ANNS.ChapterIII.RegularIntegration.Param.measure_coefficients] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
