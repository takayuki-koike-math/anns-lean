import ANNS.ChapterIII.TopKahlerEstimate
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_111
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.estimate_rep
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_2_111
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_of_approximable
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.original_test_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_test_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_comparison
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.uniform_cost
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.change_weak
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.approximable
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.perturb_complete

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_111
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_of_approximable,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.approximable,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_184,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.estimate_rep
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_111,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weight_congr] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_2_111
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.remark_2_108,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_bounds] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.solve_of_approximable
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.original_test_bound,`ANNS.ChapterIII.L2Existence.maximal_test_range] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.original_test_bound
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_test_bound,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.move_bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_test_bound
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_comparison,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.move_testB] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.complete_comparison
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.uniform_cost,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.minimal_solution,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.change_closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.uniform_cost
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.section_change,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverseWeight_le] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.change_weak
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.move_pair,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.move_testB] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.approximable
    [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.perturb_complete,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.perturb_compact,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.perturb_kahler] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.perturb_complete
    [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.length_transfer,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.perturb_distance] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
