import ANNS.ChapterIII.FormalHodgeAdjoints
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_105
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lambda_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lambda_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_formal
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_formal
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.stokes
#print axioms ANNS.ChapterIII.ComplexGeometry.HodgeVolume.volume_existsUnique
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.lambda_monomial
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pair_star
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.antiDag_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.holDag_type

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mini_2_105
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_formal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_formal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lambda_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.l2_separates,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.stokes_part] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lambda_eq
    [`ANNS.ChapterIII.Bidegree.FiberHodge.lower_formula,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.wedge_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lambda_unique
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lambda_adjoint,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.point_pos] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_formal
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_green,`ANNS.ChapterIII.Bidegree.FiberHodge.hol_unstar,`ANNS.ChapterIII.Bidegree.FiberHodge.mixed_hol_product,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_147] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_formal
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_green,`ANNS.ChapterIII.Bidegree.FiberHodge.anti_unstar,`ANNS.ChapterIII.Bidegree.FiberHodge.mixed_anti_product,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.MetricRule.pair] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.stokes
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chart_stokes,`ANNS.ChapterIII.Bidegree.FiberHodge.derived_integral,`ANNS.ChapterIII.Bidegree.FiberHodge.derivative_integral,`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.integral_subset] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HodgeVolume.volume_existsUnique
    [`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.patch_compatible,`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.factor_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.lambda_monomial
    [`ANNS.ChapterIII.Bidegree.FiberHodge.lambda_star,`ANNS.ChapterIII.Bidegree.FiberHodge.lambda_indices] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pair_star
    [`ANNS.ChapterIII.Bidegree.FiberHodge.metricHodge_wedge] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.antiDag_zero
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.degree_vanish] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.holDag_type
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.star_type] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
