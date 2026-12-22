import ANNS.ChapterIII.CurveGeometricIntersection
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_196_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_197_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_198
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_199_actual
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.deformation198
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_201_geometric
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair_symm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_202_divisor
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_204_geometric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.model
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.first_chern
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.tensor_slot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_curve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_surface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_surface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_integral_degree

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_196_integral
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.integral_chern,`ANNS.ChapterIII.ComplexGeometry.CurveMass.mass_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.point_integral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.onto_divisors,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.oriented_degree] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_197_integral
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.integral_chern,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.divisor_value] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_198
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.signed_eval,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.trace_degree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.current_exists,`ANNS.ChapterIII.ComplexGeometry.CurveMass.along_integral,`ANNS.ChapterIII.ComplexGeometry.CurveMass.density_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.scalar_integral] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_199_actual
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_198,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.pulled_integral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.curveDegree_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.deformation198
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.integral198_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.deformation_invariance] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_201_geometric
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.test_of_weights,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.LocalFormula.ReadsCurrent.full,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.reads_intrinsic,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.integral_common] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair_symm
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair_integral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.intrinsic_surface,`ANNS.ChapterIII.ComplexGeometry.CurveMass.geometric_cut,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.signed_cut,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.symmetric] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_202_divisor
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_202_cycle,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.bundlePair_integral,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.topNumber_congr] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.formula_204_geometric
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.geometric_cut,`ANNS.ChapterIII.ComplexGeometry.CurveMass.productCycle] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.model
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.cutoff,`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.geometric,`ANNS.ChapterIII.ComplexGeometry.CurveMass.along_integral] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.first_chern
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.classes,`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.choices,`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.directTrace,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.cl_congr] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.tensor_slot
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.add,`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.cons,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.cl_tensor] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization.source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.of_source] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_surface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_surface_hom,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveNormalization.source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_surface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.small_family,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.with_given_terms] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_integral
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.surjective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.IntegralDegree.eq,`ANNS.ChapterIII.ComplexGeometry.CurveMass.integral_chern] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_integral_degree
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_comparison,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.degree_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
