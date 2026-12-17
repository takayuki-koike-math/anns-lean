import ANNS.ChapterIII.ProjectiveDegrees
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.LineDegree.class_surjective
#print axioms ANNS.ChapterIII.ComplexGeometry.LineDegree.degree
#print axioms ANNS.ChapterIII.ComplexGeometry.LineDegree.tangent_twist_sheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.view_integrable
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.stokes
#print axioms ANNS.ChapterIII.ComplexGeometry.LineDegree.remark_2_25
#print axioms ANNS.ChapterIII.ComplexGeometry.LineDegree.integralCurvature_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.class_frame
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.quotient_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.normalized_ddc
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.mini_2_26
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.integral_one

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LineDegree.class_surjective
    [`ANNS.ChapterIII.ComplexGeometry.LineDegree.pairFrame,`ANNS.ChapterIII.ComplexGeometry.LineDegree.split_plane,`ANNS.ChapterIII.ComplexGeometry.LineDegree.PairFrames.represent] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LineDegree.degree
    [`ANNS.ChapterIII.ComplexGeometry.LineDegree.degree_bijective,`ANNS.ChapterIII.ComplexGeometry.LineDegree.class_eq_iff,`ANNS.ChapterIII.ComplexGeometry.LineDegree.classOf_eq_zero_iff,`ANNS.ChapterIII.ComplexGeometry.LineDegree.disk_log] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LineDegree.tangent_twist_sheaf
    [`ANNS.ChapterIII.ComplexGeometry.LineDegree.tangent_twist,`ANNS.ChapterIII.ComplexGeometry.LineDegree.tangent_square,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.negative_square,`ANNS.ChapterIII.ComplexGeometry.Tautological.twist_class] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.view_integrable
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.support_piece,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.consistent_integrable,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.view_change,`MeasureTheory.integrableOn_image_iff_integrableOn_abs_det_fderiv_smul] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.stokes
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.piece_stokes,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.plane_derivative,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.primitive_partial,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Cutoffs.pieces,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integral_eq] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LineDegree.remark_2_25
    [`ANNS.ChapterIII.ComplexGeometry.LineDegree.tangent_twist,`ANNS.ChapterIII.ComplexGeometry.LineDegree.period_tangent,`ANNS.ChapterIII.ComplexGeometry.LineDegree.positive_generator,`ANNS.ChapterIII.ComplexGeometry.LineDegree.period_degree,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.stokes,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integral_chern,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LineDegree.integralCurvature_degree
    [`ANNS.ChapterIII.ComplexGeometry.LineDegree.transfer,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.deRhamTwo_natural,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22,`ANNS.ChapterIII.ComplexGeometry.LineDegree.period_degree] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.class_frame
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.fiberEquiv,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.kernel_evaluation,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.read_dual] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.quotient_metric
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.metric_minimum,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.local_read,`ANNS.ChapterIII.FubiniStudy.quotient_sq] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.normalized_ddc
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.formula_395,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_of_weight,`ANNS.ChapterIII.FubiniStudy.ddc_logSection] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.mini_2_26
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.quotient_metric,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.isPositive,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.formula_395,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.positive_of_cover,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.positive_overlap,`ANNS.ChapterIII.FubiniStudy.fs_posDef,`ANNS.ChapterIII.FubiniStudy.lower_estimate,`ANNS.ChapterIII.FubiniStudy.fs_h,`ANNS.ChapterIII.FubiniStudy.pairing_bound] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.integral_one
    [`ANNS.ChapterIII.ComplexGeometry.LineDegree.integralCurvature_hyperplane,`ANNS.ChapterIII.ComplexGeometry.LineDegree.period_dual] [`Oka.AnalyticSheaf.oka_first]
