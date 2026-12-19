import ANNS.ChapterIII.CoordinateIntersection
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.example_2_101
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.product_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.isProduct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.IsProduct.local_wedge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.local_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.intersection
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.evaluation
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.lelong_poincare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.normal_entry
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.off_normal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.pulls
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.integration_type
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.global_formula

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.example_2_101
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.product_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.coefficient_product,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.support,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.mass] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.product_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.IsProduct.unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.isProduct,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.intersection,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Pull.unique] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.isProduct
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.lelong_poincare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.pulls,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.restriction_action,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.ddc_potential] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.IsProduct.local_wedge
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Pull.potential,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.compact_wedge,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.restrict_action] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.local_value
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.local_product,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.compact_dd,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.action_product] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.intersection
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.coefficient_product,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.action_product,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.top_recover] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.evaluation
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.lap_axis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.sample_second,`ANNS.OneVariable.Radial.fundamental_solution] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.lelong_poincare
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.rowAction_separates,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.ddc_action,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.axis_action,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.determinant_rows,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.normal_entry,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.off_normal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.normal_entry
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.fubini,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.normal_slice,`ANNS.OneVariable.Radial.fundamental_solution] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.off_normal
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.vertical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.directional_integral] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.pulls
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.pull_potential,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.log_self,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Potential.scaled] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.integration_type
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.total_continuous,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.total_type,`ANNS.ChapterIII.Bidegree.Frame.reconstruct_type] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.global_formula
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.divisor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.smooth_axis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
