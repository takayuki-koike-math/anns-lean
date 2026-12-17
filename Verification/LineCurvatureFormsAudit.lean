import ANNS.ChapterIII.LineCurvatureForms
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149_gamma
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_change
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_real
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_harmonic
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mini_2_21_rescale
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_150
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.exact_difference
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mini_2_21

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149_gamma
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.exponential,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.form_exp,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.chern_equation] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_partial,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_148,`ANNS.ChapterIII.Bidegree.ddc_forms] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_change
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.theta_change,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.left_transition] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_closed
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.exterior_square] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_real
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_bar] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_harmonic
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.lineTheta_change] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mini_2_21_rescale
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.ratio_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psi_unique,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psi_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.rescale] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_150
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.phi_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psi_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_149] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.exact_difference
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.realPrimitive_formula,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.formula_150,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.dcPsi_real] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mini_2_21
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.exact_difference,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dr_equal_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.realClass] [`Oka.AnalyticSheaf.oka_first]
