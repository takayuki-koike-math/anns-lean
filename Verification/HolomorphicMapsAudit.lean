import ANNS.ChapterIII.HolomorphicMaps
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.CpxSp.definition_2_33
#print axioms ANNS.ChapterIII.ComplexGeometry.CpxSp.residue_id
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.induces_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.finite_taylor
#print axioms ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.morphism_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.mini_exercise_2_34
#print axioms ANNS.ChapterIII.ComplexGeometry.CpxSp.definition_2_35
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.example_2_35
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.endEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.scale_stalk
#print axioms ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.quotient
#print axioms ANNS.ChapterIII.ComplexGeometry.proposition_2_36_i
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.iteratedChart
#print axioms ANNS.ChapterIII.ComplexGeometry.proposition_2_36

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CpxSp.residue_id
    [`ANNS.ChapterII.Ringed.LocRingSpC.residue_identity] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.induces_iff
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.pulls_iff,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.universal,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.kernel_iff] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.finite_taylor
    [`ANNS.ChapterIII.ComplexGeometry.FiniteTaylor.Parameters.approx,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.parameter_span,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.center_parameter,`ANNS.ChapterIII.Weierstrass.maximal_eq_coordinates] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.morphism_ext
    [`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.stalk_ext,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.local_ext,`ANNS.ChapterIII.ComplexGeometry.FiniteTaylor.hom_ext,`ANNS.ChapterIII.ComplexGeometry.FiniteTaylor.all_orders,`ANNS.ChapterIII.ComplexGeometry.FiniteTaylor.polynomial_agreement,`ANNS.ChapterI.theorem_5_15_local,`ANNS.ChapterIII.ComplexGeometry.ClosedEmbedding.ext] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.mini_exercise_2_34
    [`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.realization,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.extend,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.shrink,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.common_lift,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.toModel_pull,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.morphism_ext,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.germ_formula,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.pullsOn_germs,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.window_kernel,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.inside_kernel,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.inducesOn_iff,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.off_support,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.noetherian,`ANNS.ChapterIII.ComplexGeometry.Patch.noetherian,`ANNS.ChapterI.theorem_5_15_local] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.example_2_35
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.preserves,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.scale_eps,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.scale_slope,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.slope_scale] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.endEquiv
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.scale_slope,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.ext_global,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.dual_action,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.infinitesimal_square,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.complexSpace,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.scale_stalk
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.stalk_action,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.dual_action,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.stalkIso_global] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.quotient
    [`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.projected,`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.project,`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.complete,`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.local_presentation,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.common_lift,`ANNS.ChapterIII.Coherence.scalar_generators] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.proposition_2_36_i
    [`ANNS.ChapterIII.ComplexGeometry.IsComplexSpace.coherent,`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.quotient,`ANNS.ChapterIII.ComplexGeometry.Window.coherent_of_cover,`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.iteratedChart
    [`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.byLifts,`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.exists_over,`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.presentation,`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.compatibility,`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.joint_coherent,`ANNS.ChapterIII.ComplexGeometry.ClosedChart.iso,`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.proposition_2_36
    [`ANNS.ChapterIII.ComplexGeometry.IsComplexSpace.coherent,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.iteratedChart,`ANNS.ChapterIII.ComplexGeometry.QuotientCoherence.project,`Oka.AnalyticSheaf.oka_first] []
