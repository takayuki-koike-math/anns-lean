import ANNS.ChapterIII.SurfaceMetrics
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_151
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.NormData.metric
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.tangent_change
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.eq_ddc
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integral_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.example_2_23_i
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.example_2_23_ii
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.example_2_23_iii
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.VariableRatio.remark_2_24_nonconstant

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_151
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149_I,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logLength_eq] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.NormData.metric
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.NormData.smooth_pair,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.NormData.pair_change] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.tangent_change
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.coordinate,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.recip_derivative,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.axis_chart] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.eq_ddc
    [`ANNS.ChapterIII.Bidegree.ddc_evaluate,`ANNS.ChapterIII.FubiniStudy.curvature_curve] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.integral_eq
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.inversion_jacobian,`MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.example_2_23_i
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.fs_curvature,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.fsCover,`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.plane_fs,`ANNS.ChapterIII.FubiniStudy.plane_mass,`Complex.integral_comp_polarCoord_symm,`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.curvature_eq,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_of_weight] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.example_2_23_ii
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.real_metric,`ANNS.ChapterIII.FubiniStudy.flat] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.example_2_23_iii
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.poincareCover,`ANNS.ChapterIII.ComplexGeometry.Tangent.RadialCover.real_metric,`ANNS.ChapterIII.FubiniStudy.formula_153] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.VariableRatio.remark_2_24_nonconstant
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.VariableRatio.factor,`ANNS.ChapterIII.ComplexGeometry.Tangent.VariableRatio.curvature_eq,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_of_weight] [`Oka.AnalyticSheaf.oka_first]
