import ANNS.ChapterIII.MetricSmoothApproximation
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.MetricRegularization.estimate_187
#print axioms ANNS.ChapterIII.MetricRegularization.nadel
#print axioms ANNS.ChapterIII.MetricRegularization.regularization_input
#print axioms ANNS.ChapterIII.MetricRegularization.Assembly.deficit_limit
#print axioms ANNS.ChapterIII.MetricRegularization.Assembly.increases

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
  checkReferences `ANNS.ChapterIII.MetricRegularization.estimate_187
    [`ANNS.ChapterIII.MetricRegularization.sigma_of_exhaustion,`ANNS.ChapterIII.MetricRegularization.theorem_2_113,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterIII.MetricRegularization.regularization_input] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.MetricRegularization.nadel
    [`ANNS.ChapterIII.MetricRegularization.sigma_of_exhaustion,`ANNS.ChapterIII.MetricRegularization.theorem_2_135,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135,`ANNS.ChapterIII.MetricRegularization.regularization_input] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.MetricRegularization.regularization_input
    [`ANNS.ChapterIII.MetricRegularization.global_approximation,`ANNS.ChapterIII.MetricRegularization.assemble,`ANNS.ChapterIII.MetricRegularization.Assembly.regularizes,`ANNS.ChapterIII.MetricRegularization.Assembly.increases,`ANNS.ChapterIII.MetricRegularization.Assembly.vanishing_errors,`ANNS.ChapterIII.MetricRegularization.Assembly.deficit_bound,`ANNS.ChapterIII.MetricRegularization.Assembly.deficit_limit,`ANNS.ChapterIII.MetricRegularization.scale_change] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135]
  checkReferences `ANNS.ChapterIII.MetricRegularization.Assembly.deficit_limit
    [`ANNS.ChapterIII.MetricRegularization.Assembly.meets_tail,`ANNS.ChapterIII.MetricRegularization.WeightChart.raw_matrix_tail,`ANNS.ChapterIII.MetricRegularization.kernel_order,`ANNS.ChapterIII.MetricRegularization.finSoft_matrix] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135]
  checkReferences `ANNS.ChapterIII.MetricRegularization.Assembly.increases
    [`ANNS.ChapterIII.MetricRegularization.Assembly.combined_limit,`ANNS.ChapterIII.MetricRegularization.Assembly.combined_anti,`ANNS.ChapterIII.MetricRegularization.Assembly.combined_smooth,`ANNS.ChapterIII.MetricRegularization.softMax_smooth] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135]
