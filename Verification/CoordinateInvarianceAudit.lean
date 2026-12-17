import ANNS.ChapterIII.CoordinateInvariance
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Bidegree.Substitution.formula_125
#print axioms ANNS.ChapterIII.Bidegree.formula_125_tests
#print axioms ANNS.ChapterIII.Bidegree.pullCurrent_action
#print axioms ANNS.ChapterIII.Bidegree.pullCurrent_type
#print axioms ANNS.ChapterIII.Bidegree.pullCurrent_real
#print axioms ANNS.ChapterIII.Bidegree.formula_125_currents
#print axioms ANNS.ChapterIII.Bidegree.pullCurrent_ddc
#print axioms ANNS.ChapterIII.Bidegree.pointwise_invariants
#print axioms ANNS.ChapterIII.Bidegree.semipositive_current_iff
#print axioms ANNS.ChapterIII.NormalCoordinates.formula_126
#print axioms ANNS.ChapterIII.Bidegree.realize11_back
#print axioms ANNS.ChapterIII.Sylvester.congruence
#print axioms ANNS.ChapterIII.NormalCoordinates.metric_invariants
#print axioms ANNS.ChapterIII.NormalCoordinates.closed_pull_iff
#print axioms ANNS.ChapterIII.NormalCoordinates.coordinates_closed
#print axioms ANNS.ChapterIII.NormalCoordinates.adapted_chart
#print axioms ANNS.ChapterIII.Levi.formula_127
#print axioms ANNS.ChapterIII.NormalCoordinates.hessian_invariants
#print axioms ANNS.ChapterIII.Hypersurface.formula_128
#print axioms ANNS.ChapterIII.Hypersurface.defining_pull
#print axioms ANNS.ChapterIII.Hypersurface.chart_invariants
#print axioms ANNS.ChapterIII.Hypersurface.leviFlat_iff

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
  checkReferences `ANNS.ChapterIII.Bidegree.Substitution.formula_125
    [`ANNS.ChapterIII.Bidegree.Substitution.partial_scalarMap,`ANNS.ChapterIII.Bidegree.Substitution.second_cancel,`ANNS.ChapterIII.Bidegree.partial_comm] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.formula_125_tests
    [`ANNS.ChapterIII.Bidegree.Substitution.formula_125,`ANNS.ChapterIII.Bidegree.includeForm_derivative] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.pullCurrent_action
    [`ANNS.ChapterIII.Bidegree.Transport.transform_action,`ANNS.ChapterIII.Bidegree.Transport.inverse_jacobian,`ANNS.VectorTestFunctions.continuous_of_fixedSupport] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.formula_125_currents
    [`ANNS.ChapterIII.Bidegree.formula_125_tests,`ANNS.ChapterIII.Bidegree.action_derivative,`ANNS.ChapterIII.Bidegree.transposed,`ANNS.ChapterIII.Bidegree.action_ext] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.semipositive_current_iff
    [`ANNS.ChapterIII.Bidegree.IsPositiveMeasure.transport,`ANNS.ChapterIII.Bidegree.action_rows,`ANNS.ChapterIII.Bidegree.rowTest_pull,`ANNS.ChapterIII.Bidegree.matrixCurrent_real] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.realize11_back
    [`ANNS.ChapterIII.Bidegree.back_oneOne,`ANNS.ChapterIII.NormalCoordinates.form_pull] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Sylvester.congruence
    [`ANNS.ChapterIII.OneOne.lemma_1_8,`ANNS.ChapterIII.Sylvester.pos_mono] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.NormalCoordinates.closed_pull_iff
    [`extDeriv_pullback,`ANNS.ChapterIII.NormalCoordinates.form_deriv] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Levi.formula_127
    [`ANNS.ChapterIII.Levi.levi_comp,`ANNS.ChapterIII.Levi.Db_chain] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Hypersurface.chart_invariants
    [`ANNS.ChapterIII.Hypersurface.formula_128,`ANNS.ChapterIII.Hypersurface.mini_exercise_1_12_iv,`ANNS.ChapterIII.Sylvester.inertia_pull,`ANNS.ChapterIII.Hypersurface.transition_pull] [`Oka.AnalyticSheaf.oka_first]
