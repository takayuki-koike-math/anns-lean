import ANNS.ChapterIII.CurveResolutionComparison
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.compare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.comparison_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.removable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.bijective_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.number_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.pair_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.period_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.resolver
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization.smooth_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.transverse_count
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair_curve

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.compare
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.analytic_comparison,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.equal_on_good] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.comparison_limit
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.fiber_limit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.good_punctured] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.removable
    [`Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.bijective_degree
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.weighted_range,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.onto_divisors] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.number_independent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.resolved_degree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.CurveChange.compare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.bijective_degree] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.pair_independent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.linePair_independent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.resolved_degree] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.period_independent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_199,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.number_independent] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.resolver
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization.source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.normal_space,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.over_open] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization.smooth_point
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization.regular_generators,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.tangent_criterion] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.transverse_count
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.resolver,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.proposition_2_143] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair_curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.resolver,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.pair_curve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
