import ANNS.ChapterIII.NadelCoherence
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.cutoff_of_pole_data
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.corrects_of_113
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_cutoff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.analytic_discrepancy
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Represents.analytic_coeff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.readCanonical_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.annular_data
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.approximate
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.weak_section
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.jets_of_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.order_of_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.eq_generated
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.familyHull_coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.of_all_jets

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_chart
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.corrections_of_poles,`ANNS.ChapterIII.ComplexGeometry.Multiplier.eq_generated,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.familyHull_coherent,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterI.theorem_5_15_local,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.cutoff_of_pole_data
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.annular_data,`ANNS.ChapterIII.ComplexGeometry.Multiplier.derivative_integrable,`ANNS.ChapterIII.ComplexGeometry.Multiplier.corrects_of_113] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.corrects_of_113
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_cutoff,`ANNS.ChapterIII.ComplexGeometry.Multiplier.canonical_weak,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.readCanonical_finite] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_cutoff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.analytic_discrepancy,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.closed_testD] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.analytic_discrepancy
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Represents.analytic_coeff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.realize_current] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Represents.analytic_coeff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_graph,`ANNS.ChapterIII.LocalDolbeault.CR.holomorphic] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.readCanonical_finite
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_line_form] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.annular_data
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.Reads.diff_field,`ANNS.ChapterIII.ComplexGeometry.Multiplier.Reads.diff_zero,`ANNS.ChapterIII.ComplexGeometry.Multiplier.db_cut] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.approximate
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.weak_section,`ANNS.ChapterIII.ComplexGeometry.Multiplier.jets_of_integral] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.weak_section
    [`ANNS.ChapterIII.CauchyRiemann.weak_iff_analytic_representative] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.jets_of_integral
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.order_of_integral,`ANNS.ChapterIII.ComplexGeometry.Multiplier.centered_power] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.order_of_integral
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.radial,`ANNS.ChapterIII.WeightedIntegral.mini_exercise_2_63_ii] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.eq_generated
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.eq_of_jets,`ANNS.ChapterIII.ComplexGeometry.Multiplier.of_all_jets] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.familyHull_coherent
    [`Oka.Grauert.Uniformity.hull_coherent,`Oka.Stein.IsStein.cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.of_all_jets
    [`ANNS.ChapterI.theorem_5_15_local] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
