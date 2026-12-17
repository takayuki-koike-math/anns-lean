import ANNS.ChapterIII.BundleOperations
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.iso_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Tensor.iso_pure
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.DirectSum.bilimit
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.wedge_good
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.bundle_zpower
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.cech_transition
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.partialZ
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.duality
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.omegaWithZero
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.canonical_cech
#print axioms ANNS.ChapterIII.ComplexGeometry.Tautological.transition_mk
#print axioms ANNS.ChapterIII.ComplexGeometry.Tautological.formula_144
#print axioms ANNS.ChapterIII.ComplexGeometry.Tautological.exceptionalIso
#print axioms ANNS.ChapterIII.ComplexGeometry.Tautological.remark_2_15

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.iso_apply
    [`ANNS.ChapterII.Ringed.GeometricDescent.Duality.iso_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.pairing] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Tensor.iso_pure
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Tensor.pure,`ANNS.ChapterIII.ComplexGeometry.HolBundle.swap_pure,`ANNS.ChapterII.Ringed.GeometricDescent.Operators.tensorIso_apply] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.DirectSum.bilimit
    [`CategoryTheory.Limits.isBinaryBilimitOfTotal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.onFibers_add] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.wedge_good
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.change_good,`ANNS.ChapterIII.ComplexGeometry.Atlas.good_alternating] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.bundle_zpower
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.zpower_class,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.dual_class,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.tensor_class,`ANNS.ChapterII.Ringed.RankDescent.dual_class] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.cech_transition
    [`ANNS.ChapterII.Ringed.RankDescent.Triv.line_change] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.partialZ
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.chart_derivative,`mfderiv_chartAt_eq_tangentCoordChange] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.duality
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.dual_basis] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.omegaWithZero
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.zeroIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Tensor.iso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.canonical_cech
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.canonical_transition,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Exterior.top_action,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.transpose] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tautological.transition_mk
    [`ANNS.ChapterIII.ComplexGeometry.Tautological.transition,`ANNS.ChapterIII.ComplexGeometry.Tautological.generator_eq] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tautological.formula_144
    [`ANNS.ChapterIII.ComplexGeometry.Tautological.param_lead,`ANNS.ChapterIII.ComplexGeometry.Tautological.param_rest] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tautological.exceptionalIso
    [`ANNS.ChapterIII.ComplexGeometry.Tautological.centered,`ANNS.ChapterIII.ComplexGeometry.Tautological.admitted] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tautological.remark_2_15
    [`ANNS.ChapterIII.ComplexGeometry.Tautological.noninjective,`ANNS.ChapterIII.ComplexGeometry.Tautological.curveIso,`ANNS.ChapterIII.ComplexGeometry.Tautological.puncturedIso,`ANNS.ChapterIII.ComplexGeometry.Tautological.incidence_closed,`isProperMap_snd_of_compactSpace] [`Oka.AnalyticSheaf.oka_first]
