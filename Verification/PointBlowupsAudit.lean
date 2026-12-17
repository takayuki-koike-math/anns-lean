import ANNS.ChapterIII.PointBlowups
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.manifold
#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.remark_2_15
#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.matrix_factor
#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.independent
#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.compare_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.native_natural
#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.curve
#print axioms ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.projectivized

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.manifold
    [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.proper,`ANNS.ChapterIII.ComplexGeometry.Tautological.proper,`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.manifold,`ANNS.ChapterIII.ComplexGeometry.Patching.Cover.separated] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.remark_2_15
    [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.hypersurface,`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.noninjective,`ANNS.ChapterIII.ComplexGeometry.Tautological.noninjective,`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.curveIso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.matrix_factor
    [`Oka.Cartan.hadamard] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.independent
    [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.over_ringed,`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.transport_regular,`ANNS.ChapterIII.ComplexGeometry.PointBlowup.matrix_factor,`Oka.Cartan.hadamard] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.compare_unique
    [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.dense] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.native_natural
    [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.differential_comp] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.curve
    [`ANNS.ChapterIII.ComplexGeometry.Tautological.curveIso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.projectivized
    [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.exceptionalIso] [`Oka.AnalyticSheaf.oka_first]
