import ANNS.ChapterIII.ComplexSpaces
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_27
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.radical_stalk
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.equations_coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.strict
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.definition_2_28
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.formula_156
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.universal
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.closedIso_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.definition_2_29
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.isComplexSpace
#print axioms ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.reduced_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.remark_2_30
#print axioms ANNS.ChapterIII.ComplexGeometry.example_2_31_i
#print axioms ANNS.ChapterIII.ComplexGeometry.example_2_31_i_submanifold
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.example_2_31_ii
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.double_formula
#print axioms ANNS.ChapterIII.ComplexGeometry.Node.example_2_31_iii
#print axioms ANNS.ChapterIII.ComplexGeometry.Node.vanishing
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.example_2_32
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.no_accumulation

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.radical_stalk
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.germ_vanish_iff] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.equations_coherent
    [`ANNS.ChapterIII.Coherence.coherent_family,`ANNS.ChapterIII.ComplexGeometry.Atlas.coherent,`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.strict
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.germ_ideal,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.germ_not_unit] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.definition_2_28
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.support_eqns,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.germRestrict_surjective,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.germRestrict_ker] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.formula_156
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.support_eq,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.restrictionIso,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.quotientIso,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.residue_surj,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.local_lifts,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.stalkQuotient,`ANNS.ChapterII.SheafModules.cokernelStalkIso,`ANNS.ChapterIII.ComplexGeometry.inverse_image_of_inducing] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.universal
    [`ANNS.ChapterIII.ComplexGeometry.ClosedEmbedding.Presentation.factor,`ANNS.ChapterIII.ComplexGeometry.ClosedEmbedding.mono,`ANNS.ChapterIII.ComplexGeometry.Embedding.fullyFaithful,`ANNS.ChapterIII.ComplexGeometry.RingQuotient.induced_comp] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.closedIso_comp
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.identify_comp,`ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.local_lifts] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.isComplexSpace
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.quotientModeled,`ANNS.ChapterIII.ComplexGeometry.ClosedChart.iso,`ANNS.ChapterIII.ComplexGeometry.ClosedChart.matching,`ANNS.ChapterIII.ComplexGeometry.ClosedChart.coherent,`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.reduced_iff
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.stalkQuotient,`Ideal.isRadical_iff_quotient_reduced] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.remark_2_30
    [`ANNS.ChapterIII.ComplexGeometry.QuotientModeledAt.compact_chart,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.locallyCompact] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.example_2_31_i
    [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.zeroIso,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.zero_coherent,`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.example_2_31_i_submanifold
    [`ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_i,`ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_ii,`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.spans,`ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.closedIso] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.example_2_31_ii
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.dimension_zero,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.infinitesimal_ne,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.infinitesimal_square,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.kernel_taylor,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.linearPart_ker,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.singular,`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.double_formula
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.taylor_apply,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.jetFun_ofFun,`ANNS.ChapterIII.ComplexGeometry.EuclideanGerm.equivalence_germ] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Node.example_2_31_iii
    [`ANNS.ChapterIII.ComplexGeometry.Node.intersection,`ANNS.ChapterIII.ComplexGeometry.Node.radical_zero,`ANNS.ChapterIII.ComplexGeometry.Node.singular,`ANNS.ChapterIII.ComplexGeometry.Node.away,`ANNS.ChapterIII.ComplexGeometry.LocalComparison.modeled,`ANNS.ChapterIII.ComplexGeometry.Node.axis_ideal,`Oka.Grauert.Coordinate.kernel,`Oka.Grauert.Coordinate.evaluate_variable,`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Node.vanishing
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.idealStalk_union,`ANNS.ChapterIII.ComplexGeometry.Node.intersection,`ANNS.ChapterIII.ComplexGeometry.Node.agree_zero,`ANNS.ChapterIII.ComplexGeometry.Node.agree_one] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.example_2_32
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.interior_of_accumulation,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.analytic_support,`ANNS.ChapterIII.Vanishing.sequence_cluster,`ANNS.ChapterIII.Vanishing.disk_cluster] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.no_accumulation
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.propagation] [`Oka.AnalyticSheaf.oka_first]
