import ANNS.ChapterIII.AnalyticIntegrationCurrents
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.of_source
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.formula_172
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.absolute
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_type
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_weak
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.measure_coefficients
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.remark_2_97
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.along_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.formula_172_iff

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.source_of_resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.of_source] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_zero
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.zero_source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.smooth_zero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.of_source] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.smooth_source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.of_source] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.of_source
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.isIntegral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.unique,`ANNS.ChapterIII.RegularIntegration.source_eq_integral,`ANNS.ChapterIII.RegularIntegration.regular_integral,`ANNS.ChapterIII.RegularIntegration.Param.current_closed,`ANNS.ChapterIII.RegularIntegration.Param.current_type,`ANNS.ChapterIII.RegularIntegration.Param.current_positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.formula_172
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_sum,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_chart_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.paired_ae,`ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.ae_outside] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.absolute
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_integrable,`ANNS.OrientedAtlasIntegral.chart_weight_integrable] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.compare_of_nonempty,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.density_swap,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.swap_positive,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.mixed,`ANNS.OrientedAtlasIntegral.finiteIntegral_independent] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_closed
    [`ANNS.ManifoldPullback.properCurrent_closed,`ANNS.ManifoldPullback.properCurrent_stokes] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_type
    [`ANNS.ChapterIII.Bidegree.Frame.other_degree,`ANNS.ChapterIII.Bidegree.back_type,`ANNS.ChapterIII.Bidegree.density_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_positive
    [`ANNS.ChapterIII.Bidegree.Frame.test_value,`ANNS.ChapterIII.Bidegree.pair_det,`ANNS.ChapterIII.Bidegree.Frame.oriented_real] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_weak
    [`ANNS.ChapterIII.Bidegree.Frame.semipositive,`ANNS.ChapterIII.Bidegree.lemma_1_7_coordinates] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.measure_coefficients
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients.weighted_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Coefficients.weighted_nn,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.density_mul,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.paired_ae] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.remark_2_97
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.along_eq_current,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.value_independent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.field_cut_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.along_unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.remark_2_97,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.exists_cutoff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.formula_172_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.computes_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.eq_current] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
