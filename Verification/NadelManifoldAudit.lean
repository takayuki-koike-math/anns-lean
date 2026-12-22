import ANNS.ChapterIII.NadelManifold
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.coherent_of_semipositive
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_ball
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_at_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_eq_ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.coherent_of_psh_plus_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.pole_data_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.pole_of_window
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.from_chart_lower
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.lower_of_monotone
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.localMass_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.complete_on_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.finite_from_chart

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_coherent,`ANNS.ChapterIII.ComplexGeometry.Multiplier.LocallyEquivalentToPsh.model,`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_psh,`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_chart,`ANNS.ChapterIII.ComplexGeometry.Multiplier.pole_data_psh,`ANNS.ChapterIII.ComplexGeometry.Multiplier.from_chart_lower,`ANNS.ChapterIII.ComplexGeometry.Multiplier.lower_of_monotone,`ANNS.ChapterIII.ComplexGeometry.Multiplier.complete_on_chart,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_metric
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_coherent,`ANNS.ChapterIII.ComplexGeometry.Multiplier.PshWeights.models,`ANNS.ChapterIII.ComplexGeometry.Multiplier.mass_in_frame,`ANNS.ChapterIII.ComplexGeometry.Multiplier.localMass_ae,`ANNS.ChapterIII.ComplexGeometry.Multiplier.pole_data_psh,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_singular
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_metric,`ANNS.ChapterIII.ComplexGeometry.Multiplier.ofWeights_eq_multiplier,`ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_eq_ideal,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.coherent_of_semipositive
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.positive_weights,`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_singular,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_psh
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.finite_positive,`ANNS.ChapterIII.ComplexGeometry.Multiplier.finite_isolated,`ANNS.ChapterIII.ComplexGeometry.Multiplier.finite_polar,`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_ball,`ANNS.ChapterIII.ComplexGeometry.Multiplier.finite_from_chart,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_ball
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.ball_data,`ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_chart,`ANNS.ChapterIII.ComplexGeometry.Multiplier.independent,`ANNS.ChapterIII.ComplexGeometry.Multiplier.coordinate_exhaustion,`ANNS.ChapterIII.ComplexGeometry.Multiplier.complete_on_chart,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_at_germ
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.LocalMass.eventually,`ANNS.ChapterIII.ComplexGeometry.Multiplier.LocallyEquivalentToPsh.point,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_eq_ideal
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_at_germ,`ANNS.ChapterIII.ComplexGeometry.Multiplier.localMass_volume,`ANNS.ChapterIII.ComplexGeometry.Multiplier.at_germ,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.coherent_of_psh_plus_smooth
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.intrinsic_coherent,`ANNS.ChapterIII.ComplexGeometry.Multiplier.localMass_shift,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.pole_data_psh
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.jetWeight_ae,`ANNS.ChapterIII.ComplexGeometry.Multiplier.pole_of_window,`ANNS.ChapterIII.Plurisubharmonic.Representation.modelWeight_data] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.pole_of_window
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.from_chart_lower,`ANNS.ChapterIII.Plurisubharmonic.Representation.smaller_ball] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.from_chart_lower
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.chart_regularization,`ANNS.ChapterIII.ComplexGeometry.Multiplier.lower_of_monotone] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.lower_of_monotone
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.TraceLower.of_decreasing,`ANNS.ChapterIII.ComplexGeometry.Multiplier.weights_converge,`ANNS.ChapterIII.ComplexGeometry.Multiplier.lower_as_current] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.localMass_iff
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.near_param_chart,`ANNS.ChapterIII.ComplexGeometry.Multiplier.near_in_chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.complete_on_chart
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.euclidean_kahler,`ANNS.ChapterIII.ComplexGeometry.Multiplier.coordinate_exhaustion,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.complete_of_exhaustion] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.finite_from_chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.finite_of_open,`ANNS.ChapterIII.ComplexGeometry.Multiplier.compare_germ,`ANNS.ChapterIII.ComplexGeometry.Multiplier.near_param] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
