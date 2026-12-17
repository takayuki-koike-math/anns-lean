import ANNS.ChapterIII.BundleConnections
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.smoothEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.definition_2_19
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.leibniz
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.graded_leibniz
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change_matrix
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.formula_146
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.square_linear
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.square
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.tensor_restrict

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.smoothEquiv
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.smooth_to_form,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.form_to_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.functionEncoding,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.section_column] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.definition_2_19
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SectionConnection.recover,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.from_sections,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.SectionConnection.read,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.local_mul,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.restrict_localSection] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.gauge,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.agrees_iff,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Gauge.operate] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.leibniz
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.connection_leibniz] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.graded_leibniz
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.total_graded,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.graded,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.exterior_wedge] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change_matrix
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transition_unit,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.unit_matrix,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Gauge.explicit] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.change_curvature
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Gauge.curvature,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.left_transition] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.formula_146
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Operator.square,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.formula_146] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.square_linear
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.curvature_linear,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.formula_146] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.square
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.formula_146,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.gauge_curvature,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.total_curvature] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.tensor_restrict
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Connection.tensor] [`Oka.AnalyticSheaf.oka_first]
