import ANNS.ChapterIII.SingularHormander
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.equation_187
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularization_if_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_current_criterion
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.smooth_lower_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_measured
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.realize_current
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.represents_iff_coefficients
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regular_coefficients
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.transferField_weak
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_regularized
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularizedEstimate
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.CommonEstimate.remove_cutoff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.CommonEstimate.remove_defect
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.projection_error
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.increasing_solution
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_all
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.compensated_cauchy
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.complete_of_exhaustion
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_mass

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.RegularizationInput,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_measured,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.SingularLower,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Solves187] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113_smooth
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularization_if_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.equation_187
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regular_coefficients,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_measured] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularization_if_smooth
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularizes_constant,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.SingularLower.smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_current_criterion
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.difference_criterion,`ANNS.ChapterIII.Plurisubharmonic.Representation.trace_evaluation] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.smooth_lower_iff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvature_levi,`ANNS.ChapterIII.Plurisubharmonic.Representation.test_order,`ANNS.ChapterIII.Plurisubharmonic.Representation.trace_on_window] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_measured
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_regularized,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.realize_current,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weakDerivative_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.WeakDerivative.transfer,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.complete_of_exhaustion] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.realize_current
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.represents_iff_coefficients,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.transferField_mass,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.IncreasesTo.first_energy] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.represents_iff_coefficients
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.fibre_gram,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Represents.coefficients,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.fibre_ae_ext,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.exists_test_match] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regular_coefficients
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Represents.coefficient_L2,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.field_coeff_bound,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.transferField_coeff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.realize_current] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.transferField_weak
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.ratio_testB,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.transferField_tested] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_regularized
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_mass,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pass_complete_bound,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.increasing_solution,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.CommonEstimate.remove_cutoff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularizedEstimate
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mass_bound,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.cost_with_majorant,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.change_lowerL2] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.CommonEstimate.remove_cutoff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.CommonEstimate.remove_defect,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.tail_mass_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.CommonEstimate.remove_defect
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.projection_error,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.localized_graph_bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.projection_error
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Projects.decrement,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.defect_fixed,`ANNS.ChapterIII.L2Existence.decrement_squeeze] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.increasing_solution
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.metric_increment,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.singular_limit,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_all] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_all
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_limit,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_dual] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.compensated_cauchy
    [`ANNS.ChapterIII.Bidegree.FiberHodge.charge_dominates,`ANNS.ChapterIII.Bidegree.FiberHodge.mixed_cauchy] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.complete_of_exhaustion
    [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.ofExhaustion_bound,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.ofExhaustion_kahler,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.complete_of_sublevels,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.controls_distance] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_mass
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lift_exists] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
