import ANNS.ChapterIII.HermitianManifolds
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.formula_139
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.tangent10_natural
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.smooth_J
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.manifold
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.vector_field_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.remark_2_6
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.formula_140
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.recover
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.realPair_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.volume_in_frame
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.unit_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.normal_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.kahler_curve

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.formula_139
    [`ANNS.ChapterIII.ComplexGeometry.Complexification.rank,`ANNS.ChapterIII.ComplexGeometry.Complexification.splitting] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.tangent10_natural
    [`ANNS.ChapterIII.ComplexGeometry.Complexification.natural] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.vector_field_iff
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.compatible] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.remark_2_6
    [`ANNS.ChapterIII.ComplexGeometry.Fundamental.smooth_iff,`ANNS.ChapterIII.ComplexGeometry.Fundamental.positive_iff] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.formula_140
    [`ANNS.ChapterIII.OneOne.formula_95] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.recover
    [`ANNS.ChapterIII.OneOne.h_omega,`ANNS.ChapterIII.ComplexGeometry.Complexification.partialZ_coordinates] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.realPair_eq
    [`ANNS.ChapterIII.OneOne.g_J] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.volume_in_frame
    [`ANNS.ChapterIII.Bidegree.remark_1_25_volume] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.unit_chart
    [`ANNS.ChapterIII.OneOne.formula_97] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.normal_iff
    [`ANNS.ChapterIII.NormalCoordinates.remark_1_25,`ANNS.ChapterIII.NormalCoordinates.closed_pull_iff] [`Oka.AnalyticSheaf.oka_first]
