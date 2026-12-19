import ANNS.ChapterIII.BochnerKodairaNakano
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_106
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_177
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_179
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvatureA_value
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.estimate_real
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.delta_operator
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.normal_test
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_hol
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_anti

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_106
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.typed_identity,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvature_bracket,`ANNS.ChapterIII.Bidegree.FiberHodge.nakano_algebra,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.energy_identity] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_177
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_hol,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_anti,`ANNS.ChapterIII.Bidegree.FiberHodge.graded_jacobi,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.square] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_formal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_formal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.box_energy,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.boxPrime_energy] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_179
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.normal_test,`ANNS.ChapterIII.Bidegree.FiberHodge.normal_connection_term,`ANNS.ChapterIII.Bidegree.FiberHodge.delta_operator,`ANNS.ChapterIII.Bidegree.FiberHodge.dual_bracket] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvatureA_value
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano_values,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theta_value] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.estimate_real
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.point_integrable,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.delta_operator
    [`ANNS.ChapterIII.Bidegree.FiberHodge.SmoothSymbol.jet,`ANNS.ChapterIII.Bidegree.FiberHodge.scalar_stationary] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.normal_test
    [`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.normal_coordinates,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.local_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_hol
    [`ANNS.ChapterIII.Bidegree.FiberHodge.bracket_hol,`ANNS.ChapterIII.Bidegree.FiberHodge.hodge_eh,`ANNS.ChapterIII.Bidegree.FiberHodge.Λ_eh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lower_anti
    [`ANNS.ChapterIII.Bidegree.FiberHodge.bracket_anti,`ANNS.ChapterIII.Bidegree.FiberHodge.hodge_ea,`ANNS.ChapterIII.Bidegree.FiberHodge.Λ_ea] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
