import ANNS.ChapterIII.Immersions
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_9
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.complexified_test
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Immersion.local_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.ProperEmbedding.image
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.ProperEmbedding.biholo
#print axioms ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.proper_embedding
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.flat_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.mini_exercise_2_10_i
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.mini_exercise_2_10_ii
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.mini_exercise_2_10_iii
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.of_mfderiv
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.smooth_structure
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.point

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_9
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.rank_test,`ANNS.ChapterIII.ComplexGeometry.rank_iff] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.complexified_test
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.tangent10_natural,`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.mfderiv_complex] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Immersion.local_embedding
    [`Oka.Stein.inverse_germ,`ANNS.ChapterIII.ComplexGeometry.Atlas.ImmersionAt.retraction] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.ProperEmbedding.image
    [`Oka.Stein.inverse_germ,`ANNS.ChapterIII.ComplexGeometry.Slice.complete_rows,`ANNS.ChapterIII.ComplexGeometry.Slice.image_equations,`ANNS.ChapterIII.ComplexGeometry.definition_2_7,`ANNS.ChapterIII.ComplexGeometry.Atlas.Embedding.on_image] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.proper_embedding
    [`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.coord_inclusion] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LeviLeaf.flat_iff
    [`ANNS.ChapterIII.Hypersurface.flat_iff_involutive_on] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LeviLeaf.mini_exercise_2_10_i
    [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.omit_iso,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.transverse] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LeviLeaf.mini_exercise_2_10_ii
    [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.graph_J,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.real_inverse,`ANNS.ChapterIII.theorem_1_18_i_iii] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.mini_exercise_2_10_iii
    [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.mini_exercise_2_10_i,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.mini_exercise_2_10_ii,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.LeafChart.transition,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.natural] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.of_mfderiv
    [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.of_centered,`ANNS.ChapterIII.Hypersurface.formula_102,`ANNS.ChapterIII.Hypersurface.tangent_pull_iff] [`Oka.AnalyticSheaf.oka_first]
