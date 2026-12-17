import ANNS.ChapterIII.Submanifolds
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.definition_2_7
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.smooth_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.analytic_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.oka_atlas
#print axioms ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_i
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.local_generators
#print axioms ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_ii
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.restrictionIso_project
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.stalkQuotient
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.inducedIso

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.definition_2_7
    [`ANNS.ChapterIII.ComplexGeometry.Slice.submersion_form,`ANNS.ChapterIII.ComplexGeometry.Slice.independent_differentials] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.smooth_embedding
    [`Manifold.IsImmersionAtOfComplement.mk_of_charts] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.oka_atlas
    [`Oka.Grauert.LocalEmbeddings.atlas] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_i
    [`Oka.Grauert.Atlas.ideal_finite,`Oka.AnalyticSheaf.oka_first,`ANNS.ChapterIII.ComplexGeometry.Atlas.coherent,`ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.analytic] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.local_generators
    [`Oka.Grauert.Coordinate.kernel,`Oka.Nullstellensatz.combination,`ANNS.ChapterIII.Coherence.spans_iff_local] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_ii
    [`ANNS.ChapterIII.ComplexGeometry.RingQuotient.descend_iso,`ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.extension_iff,`ANNS.ChapterII.Ringed.PullbackStalk.factor,`ANNS.ChapterII.Ringed.PullbackStalk.unitPoint_iso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.stalkQuotient
    [`ANNS.ChapterIII.ComplexGeometry.RingQuotient.germ_surjective] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.inducedIso
    [`Oka.Stein.Induced.rep] [`Oka.AnalyticSheaf.oka_first]
