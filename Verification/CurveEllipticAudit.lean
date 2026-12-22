import ANNS.ChapterIII.CurveElliptic
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.lemma_2_178_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_one_iff_elliptic
#print axioms ANNS.ChapterIII.ComplexGeometry.TranslationCurve.System.flow_add
#print axioms ANNS.ChapterIII.ComplexGeometry.TranslationCurve.deck_translations
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_one_of_elliptic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.lemma_2_178_disk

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.lemma_2_178_one
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.plane_of_genus_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_one_of_elliptic,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.cover_equiv,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.change_source,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.period_iso] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_one_iff_elliptic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_one_iff_frame,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.uniform,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.System.flow_add,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.System.orbit_surjective,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PeriodicCover.cover,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PeriodicCover.isLattice] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.TranslationCurve.System.flow_add
    [`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.System.stable,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.System.move_add,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.Primitive.difference] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.TranslationCurve.deck_translations
    [`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.affine,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.infinity_diff,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.cover_equiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_one_of_elliptic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_homeomorph,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.elliptic_genus,`ANNS.ChapterIII.FiberExpansion.Elliptic.curveCanonical] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.lemma_2_178_disk
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.lemma_2_178_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_zero_iff_compact_cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_gt_one_of_disk,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.disk_liouville] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
