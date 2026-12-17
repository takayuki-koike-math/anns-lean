import ANNS.ChapterIII.SheafNotation
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.constantIso
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.unitsEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.units_restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.maximalIdealEquiv_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.pointIdeal_stalk_off
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.point_coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.Tautological.sheafSum
#print axioms ANNS.ChapterIII.ComplexGeometry.Tautological.sheafDual
#print axioms ANNS.ChapterIII.ComplexGeometry.Tautological.twistZero
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.scalarOmegaKernel
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.currentIso
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.currentEquiv_restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.SmoothCoordinates.current_eval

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.constantIso
    [`ANNS.ChapterIII.ComplexGeometry.constant_iff,`ANNS.ChapterII.example_3_54_local] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.unitsEquiv
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.unitEquiv,`ANNS.ChapterIII.ComplexGeometry.Atlas.isUnit_iff] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.maximalIdealEquiv_germ
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.pointIdeal_stalk,`ANNS.ChapterIII.ComplexGeometry.Atlas.idealInclusion_germ,`ANNS.ChapterIII.ComplexGeometry.Atlas.maximalIdealEquiv] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.pointIdeal_stalk_off
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.idealStalk_off] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.point_coherent
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.analytic_singleton,`ANNS.ChapterIII.ComplexGeometry.Atlas.coherent_ideal,`Oka.Grauert.Atlas.ideal_finite,`Oka.AnalyticSheaf.oka_first] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tautological.sheafSum
    [`ANNS.ChapterIII.ComplexGeometry.Tautological.twist_sum,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Tensor.iso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tautological.sheafDual
    [`ANNS.ChapterIII.ComplexGeometry.Tautological.twist_dual,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.iso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.scalarOmegaKernel
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaTrivial,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaKernelIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.sectionIso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.currentIso
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.currents_eq,`ANNS.ChapterIII.ComplexGeometry.Tangent.testFrames,`ANNS.ChapterIII.ComplexGeometry.Currents.isSheaf,`ANNS.BundleCoverCurrents.exists_unique_gluing,`ANNS.ChapterII.definition_3_50_gluing] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.currentEquiv_restrict
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.currentIso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.SmoothCoordinates.current_eval
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.SmoothCoordinates.restriction_eval] [`Oka.AnalyticSheaf.oka_first]
