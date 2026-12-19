import ANNS.ChapterIII.Kodaira
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Kodaira.theorem_2_119
#print axioms ANNS.ChapterIII.ComplexGeometry.Kodaira.vanishing_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.Kodaira.vanishing_piece
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.LocalIsomorphism.positive
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.LocalIsomorphism.curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_119_pure
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.kodaira_linear
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.kodaira_dol
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvatureMetric_kahler
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gamma_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.vanishing_of_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.primitive_current
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_graph
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_minimal
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.asDistribution
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.col_matching
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2Column_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coord_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coeff_bound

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Kodaira.theorem_2_119
    [`ANNS.ChapterIII.ComplexGeometry.Kodaira.vanishing_sum,`ANNS.ChapterIII.ComplexGeometry.Kodaira.vanishing_direct,`ANNS.ChapterIII.ComplexGeometry.Kodaira.vanishing_piece] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Kodaira.vanishing_direct
    [`Oka.Grauert.FiniteComparison.cohomology,`Oka.Grauert.ClosedSupport.finite,`ANNS.ChapterIII.Cartan.vanishing_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Kodaira.vanishing_piece
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_119_pure,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.LocalIsomorphism.positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.LocalIsomorphism.positive
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.LocalIsomorphism.curvature] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.LocalIsomorphism.curvature
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_of_weight,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.LocalIsomorphism.weight] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_119_pure
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.kodaira_dol,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveComparison] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.kodaira_linear
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.kodaira_dol,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.dolbeaultIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.kodaira_dol
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dol_excess,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvatureMetric_kahler,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.top_bounds,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gamma_curvature,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.vanishing_of_bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvatureMetric_kahler
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.matrixIn_curvature,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.curvature_levi,`ANNS.ChapterIII.Plurisubharmonic.Chain.hessian_closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano_curvature
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.central_nakano,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.line_self] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.gamma_curvature
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.eigenvalue_curvature] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.vanishing_of_bound
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.primitive_current,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.current_class] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.primitive_current
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.compact_existence,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_graph,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.asDistribution_test] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_graph
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_minimal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chern_graph] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_minimal
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_d_continuous,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.distribution_continuous] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.asDistribution
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.col_matching,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2Column] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.col_matching
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.embed_dense,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2Column_continuous] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2Column_continuous
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coord_continuous] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coord_continuous
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coeff_bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coeff_bound
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.display_bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
