import ANNS.ChapterIII.IntegralIntersectionNumbers
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.IntersectionCup.pairing_ordinary
#print axioms ANNS.ChapterIII.IntersectionCup.pairing_curvature
#print axioms ANNS.ChapterIII.IntersectionCup.pairing
#print axioms ANNS.ChapterIII.IntersectionCup.formula_202_ordinary
#print axioms ANNS.ChapterIII.IntersectionCup.formula_203_ordinary
#print axioms ANNS.ChapterIII.IntersectionCup.ordinaryC1_pull
#print axioms ANNS.ChapterIII.IntersectionCup.formula_203_picard
#print axioms ANNS.ChapterIII.IntersectionCup.integral_cup
#print axioms ANNS.ChapterIII.IntersectionCup.OrientedCells.fundamental_integral
#print axioms ANNS.ChapterIII.IntersectionCup.OrientedCells.fundamentalValue_product
#print axioms ANNS.ChapterIII.IntersectionCup.Diagram.integral_class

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
  checkReferences `ANNS.ChapterIII.IntersectionCup.pairing_ordinary
    [`ANNS.ChapterIII.IntersectionCup.pairing_fundamental,`ANNS.ChapterIII.IntersectionCup.formula_203_ordinary,`ANNS.ChapterIII.IntersectionCup.ChernData.family,`ANNS.ChapterIII.IntersectionCup.ChernData.common_total] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.pairing_curvature
    [`ANNS.ChapterIII.IntersectionCup.pairing_cast,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.cl_congr,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.topNumber_congr] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.pairing
    [`ANNS.ChapterIII.IntersectionCup.picNumber_add,`ANNS.ChapterIII.IntersectionCup.number_add,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.cl_add] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.formula_202_ordinary
    [`ANNS.ChapterIII.IntersectionCup.formula_203_ordinary,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.formula_202,`ANNS.ChapterIII.IntersectionCup.ordinaryProduct_pair] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.formula_203_ordinary
    [`ANNS.ChapterIII.IntersectionCup.ordinaryC1_pull,`ANNS.ChapterIII.IntersectionCup.OrientedCells.fundamentalValue_product,`ANNS.ChapterIII.IntersectionCup.integral_cup] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.ordinaryC1_pull
    [`ANNS.ChapterIII.IntersectionCup.Edge.small_comparison,`ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge.sheaf_kappa,`ANNS.ChapterIII.IntersectionCup.Edge.transgress,`ANNS.ChapterIII.IntersectionCup.Edge.primitive] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.formula_203_picard
    [`ANNS.ChapterIII.IntersectionCup.sheaf_classOne,`ANNS.ChapterII.OrderedCech.Comparison.kappa_refine,`ANNS.ChapterIII.IntersectionCup.toSections_read] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.integral_cup
    [`ANNS.ChapterIII.IntersectionCup.OrientedCells.fundamental_integral,`ANNS.ChapterIII.IntersectionCup.Diagram.period_cup,`ANNS.ChapterIII.IntersectionCup.Diagram.chern_step,`ANNS.ChapterIII.IntersectionCup.Diagram.log_front,`ANNS.ChapterIII.IntersectionCup.Diagram.edge_stokes,`ANNS.ChapterIII.IntersectionCup.Diagram.chern_stokes,`ANNS.ChapterIII.IntersectionCup.chart_stokes] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.OrientedCells.fundamental_integral
    [`ANNS.ChapterIII.IntersectionCup.Diagram.cell_integral,`ANNS.ChapterIII.IntersectionCup.cell_ae,`ANNS.ChapterIII.IntersectionCup.signed_integral,`ANNS.ChapterIII.IntersectionCup.signed_density,`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.OrientedCells.fundamentalValue_product
    [`ANNS.ChapterIII.IntersectionCup.FaceMap.pull_cup,`ANNS.ChapterIII.IntersectionCup.OrientedCells.evaluate_pull,`ANNS.ChapterIII.IntersectionCup.OrientedCells.singularClosed,`ANNS.ChapterIII.IntersectionCup.Paired.closed] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.IntersectionCup.Diagram.integral_class
    [`ANNS.ChapterIII.IntersectionCup.lift_periods,`ANNS.ChapterIII.IntersectionCup.transgression,`ANNS.ChapterIII.IntersectionCup.leibniz] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
