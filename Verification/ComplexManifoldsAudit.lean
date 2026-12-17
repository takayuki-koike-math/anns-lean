import ANNS.ChapterIII.ComplexManifolds
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.manifold_characterization
#print axioms ANNS.ChapterIII.ComplexGeometry.Modeled.mapEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.Modeled.isoEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.Modeled.functions
#print axioms ANNS.ChapterIII.ComplexGeometry.Modeled.sharp
#print axioms ANNS.ChapterIII.ComplexGeometry.Modeled.dimension_component
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.mdifferentiable_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.orientedCover
#print axioms ANNS.ChapterIII.ComplexGeometry.example_2_3_open
#print axioms ANNS.ChapterIII.ComplexGeometry.example_2_3_covering
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveAtlas.standard_manifold
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveAtlas.Hyperplane.example_2_3_hyperplanes
#print axioms ANNS.ChapterIII.ComplexGeometry.ProjectiveAtlas.change
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.example_2_3_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.BundleAtlas.of_chapter_one
#print axioms ANNS.ChapterIII.ComplexGeometry.riemann_sphere
#print axioms ANNS.ChapterIII.ComplexGeometry.corollary_2_5_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.corollary_2_5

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.manifold_characterization
    [`ANNS.ChapterIII.ComplexGeometry.Reconstruction.iso,`ANNS.ChapterIII.ComplexGeometry.Atlas.ChartModel.chart_iso] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Modeled.sharp
    [`ANNS.ChapterII.Ringed.LocRingSpC.remark_3_95] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.mdifferentiable_iff
    [`Oka.Cauchy.analyticOnNhd_of_differentiableOn] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.orientedCover
    [`ANNS.ChapterIII.Jacobian.positive_det,`ANNS.ChapterIII.Biholomorphic.det_ne] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.riemann_sphere
    [`ANNS.Projective.common_chart] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.corollary_2_5
    [`ANNS.ChapterIII.theorem_1_41,`Oka.AnalyticSheaf.oka_first,`ANNS.ChapterIII.theorem_1_32,`ANNS.ChapterIII.theorem_1_33,`Oka.Transfer.solved,`ANNS.ChapterIII.ComplexGeometry.Atlas.domainSections,`ANNS.ChapterIII.ComplexGeometry.Patch.stalk] []
