import ANNS.ChapterIII.NormalizationAndImages
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.third_coherence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.section_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization.exercise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.factorization
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_proper_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_proper_image
#print axioms ANNS.ChapterIII.ComplexGeometry.Chow.chow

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.third_coherence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.normalization,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.coherent,`Oka.Grauert.Normalize.weak_coherent] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization.exercise
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization.intrinsic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization.stalk_range,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CuspNormalization.weak_example] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.factorization
    [`Oka.Grauert.AnalyticSpace.stein_factorization] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_proper_range
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.coherent_support] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_proper_image
    [`Oka.Grauert.remmert_hausdorff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Chow.chow
    [`ANNS.ChapterIII.ComplexGeometry.Chow.coordinates] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
