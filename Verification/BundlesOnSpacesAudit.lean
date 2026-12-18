import ANNS.ChapterIII.BundlesOnSpaces
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.proposition_2_58
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.classification_symm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.lineCech_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.ofAtlas
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.values_res
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.evaluate_add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.evaluate_smul
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.continuous_values
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.nonreduced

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.proposition_2_58
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.iso_sections,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.isomorphic_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.from_rank,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.ofData,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.eval_ext,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.ext,`ANNS.ChapterII.Ringed.RankDescent.Frames.recovery,`ANNS.CousinData.Atlas.ofChange,`ANNS.CousinData.Atlas.compatible_of_actsBy,`ANNS.CousinData.Vector.vectorCore] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.classification_symm
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.proposition_2_58,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.from_rank] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.lineCech_apply
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.lines,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.classification,`ANNS.ChapterII.Ringed.RankDescent.lineClassification_apply,`ANNS.ChapterII.Ringed.Descent.remark_3_104] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.ofAtlas
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.lift,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.eval_ext,`ANNS.CousinData.Atlas.cocycle_identity] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.values_res
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.holomorphic_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.read,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.vector_ext,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.frame_change,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.evaluate_res] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.evaluate_add
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.evaluate_smul
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.continuous_values
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.values,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Object.continuous,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.continuous_value] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.nonreduced
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.epsilonUnit,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.infinitesimal_ne,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.infinitesimal_value] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
