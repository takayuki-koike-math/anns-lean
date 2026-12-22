import ANNS.ChapterIII.SingularHermitianMetrics
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.definition_2_112
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.rebase_form
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.weight_change
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.curvature_formula
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.localCurvature_change
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.localCurvature_frame
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.positive_current
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.weight_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.psh_transition
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.globalCurvature
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.constant_lower
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.regularization
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.bundleWeight_ae
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weighted_top_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weighted_top_square
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pairClass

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.definition_2_112
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.rebase_form,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.frame_sq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.rebase_form
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.rescale] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.weight_change
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.curvature_formula
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.background_current,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.smooth_entries,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.hessian_L1_add] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.localCurvature_change
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.localCurvature_frame,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.change_L1] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.localCurvature_frame
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.hessian_eq_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.shifts_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.positive_current
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.psh_curvature,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.weight_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.weight_iff
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.weak_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.local_L1] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.psh_transition
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.RepresentsWeight.shift,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.ae_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.globalCurvature
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.weightData,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.RepresentsWeight.compat] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.constant_lower
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.Regularizes.matrix_bound,`ANNS.ChapterIII.Plurisubharmonic.Representation.smaller_ball,`ANNS.ChapterIII.Plurisubharmonic.Representation.DominatesTrace.smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.regularization
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.smaller_ball,`ANNS.ChapterIII.Plurisubharmonic.Representation.decreasing_rep] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.bundleWeight_ae
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SingularMetric.rebase_equivalent,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.ae_displays] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weighted_top_pair
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_pair,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185_eq,`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.integral_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weighted_top_square
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185_eq,`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.integral_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pairClass
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weightedPair_congr,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.bundleWeight_ae] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
