import ANNS.ChapterIII.LineCurvatureSpectrum
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_metric_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_line
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_current
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_109
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_183
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.eigenvalue_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.continuous_eigenvalue
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_184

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182
    [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_metric_star,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.scalar_pair_values] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_metric_independent
    [`ANNS.ChapterIII.Bidegree.FiberHodge.top_det_cancel] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_line
    [`ANNS.ChapterIII.Bidegree.FiberHodge.canonical_line,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.metric_weight_entry] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_182_current
    [`ANNS.ChapterIII.Bidegree.FiberHodge.local_density,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gramOn_pos] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_109
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_183,`ANNS.ChapterIII.Bidegree.FiberHodge.increasing_values,`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_monomial] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_183
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.line_apply,`ANNS.ChapterIII.Bidegree.FiberHodge.occupation,`ANNS.ChapterIII.Bidegree.FiberHodge.Coframe.normalized] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.eigenvalue_chart
    [`ANNS.ChapterIII.Bidegree.FiberHodge.eigen_change,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.localEigen_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.continuous_eigenvalue
    [`ANNS.ChapterI.exercise_2,`ANNS.ChapterIII.Bidegree.FiberHodge.continuous_eigen] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_184
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.bounds_inverse,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_lower,`ANNS.ChapterIII.Bidegree.FiberHodge.firstSum_le,`ANNS.ChapterIII.Bidegree.FiberHodge.top_diagonal_lower,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.line_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gammaSum_positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
