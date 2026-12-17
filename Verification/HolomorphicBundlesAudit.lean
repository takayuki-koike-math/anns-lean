import ANNS.ChapterIII.HolomorphicBundles
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.definition_2_11
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.transition_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.charts
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.analyticBundle
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.smoothBundle
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.isoEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.theorem_2_12
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_143_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.vanish_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_143_linear
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Varying.classify
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Varying.classify_piece
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Varying.varyingHom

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.definition_2_11
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.formula_142,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Holomorphic.transitions] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.transition_apply
    [`ANNS.ChapterII.Ringed.GeometricDescent.evaluate_g] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.charts
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.to_good,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.from_good] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.unique
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Frame.expansion] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.isoEquiv
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.inverse,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.onFibers_comp] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.theorem_2_12
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Gluing.sectionIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.isoEquiv,`ANNS.ChapterII.Ringed.GeometricDescent.comparison] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_143_germ
    [`ANNS.ChapterII.Ringed.PointFiber.evaluation_section] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Varying.classify
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.theorem_2_12,`ANNS.ChapterII.Ringed.OpenRank.varyingEquiv] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Varying.varyingHom
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.homEquiv,`ANNS.ChapterII.Ringed.GeometricDescent.Locus.morphisms] [`Oka.AnalyticSheaf.oka_first]
