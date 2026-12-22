import ANNS.ChapterIII.OpenRiemannSurfaces
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.alternatives
#print axioms ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.entire_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.mittag_leffler
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.weierstrass
#print axioms ANNS.ChapterIII.PlanarRunge.runge_rational
#print axioms ANNS.ChapterIII.PlanarRunge.runge_polynomial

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.alternatives
    [`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.universal_cover,`ANNS.CousinData.Flat.PathAtlas.universal,`ANNS.ChapterIII.Uniformization.open_uniformization,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.plane_quotient,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.zero,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.cyclic,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.rank_one,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.rank_two,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.periods_basis] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.entire_iff
    [`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.disk_iff,`ANNS.ChapterIII.Uniformization.lemma_2_178_disk,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.PlaneCover.hyperbolic_iff,`ANNS.ChapterIII.ComplexGeometry.TranslationCurve.disk_liouville] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.singular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.steinPicard,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.c1_bijective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.structure_vanish] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.mittag_leffler
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.prescribed,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.additive_cousin,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.local_expansion,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.hol_vanish] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.weierstrass
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.contractible_picard,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.Equations.glue,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OpenCurve.plane_zeros_of_vanishing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.PlanarRunge.runge_rational
    [`ANNS.ChapterIII.PlanarRunge.obstruction,`ANNS.ChapterIII.PlanarRunge.hasDeriv,`ANNS.ChapterIII.PlanarRunge.kernel_mem] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.PlanarRunge.runge_polynomial
    [`ANNS.ChapterIII.PlanarRunge.obstruction,`ANNS.ChapterIII.PlanarRunge.all_kernels,`ANNS.ChapterIII.PlanarRunge.large] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
