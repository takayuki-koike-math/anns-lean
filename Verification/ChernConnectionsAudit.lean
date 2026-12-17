import ANNS.ChapterIII.ChernConnections
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_20
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.on_sections
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.graded
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_147
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_147_matrix
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.decomposition
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_148
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mixed
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.theta_type
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.skew
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.tangent_hermitian
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.tangent_in_display
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.chern_exists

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_20
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.unique,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.compatible,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.hasDbar,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.gauge,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.matrix_change,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_gauge,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_unique] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.on_sections
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.definition_2_19,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.unique] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.graded
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.compatible_iff,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.MetricRule.pair] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_147
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_147,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.unit] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_147_matrix
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.matrix_eq] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.decomposition
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.partialH,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.operate_decomp] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_148
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_148,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.unit] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mixed
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.decomposition,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.partial_square,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar_square] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.theta_type
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_148] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.skew
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.metric_curvature,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.compatible] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.tangent_hermitian
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber_hermitian,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_hermitian,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.imaginary_adj] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.tangent_in_display
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber_overlap,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.atFiber_change,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.evaluated_change] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.chern_exists
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.metric_exists_countable,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.weights,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Weights.positive,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Weights.smooth_pair,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_20] [`Oka.AnalyticSheaf.oka_first]
