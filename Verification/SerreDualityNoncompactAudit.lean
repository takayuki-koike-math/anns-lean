import ANNS.ChapterIII.SerreDualityNoncompact
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.SupportDuality.theorem_2_132_bundle
#print axioms ANNS.ChapterIII.SupportDuality.ordinaryCurrent_bijective
#print axioms ANNS.ChapterIII.SupportDuality.supportedCurrent_bijective
#print axioms ANNS.ChapterIII.SupportDuality.duality_six
#print axioms ANNS.ChapterIII.SupportDuality.six_top
#print axioms ANNS.ChapterIII.SupportDuality.theorem_2_132_manifold
#print axioms ANNS.ChapterIII.SupportDuality.iotaC_change
#print axioms ANNS.ChapterIII.SupportDuality.currentOnLF_change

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
  checkReferences `ANNS.ChapterIII.SupportDuality.theorem_2_132_bundle
    [`ANNS.ChapterIII.SupportDuality.theorem_2_132,`ANNS.ChapterIII.SupportDuality.duality_surjections,`ANNS.ChapterIII.SupportDuality.six_geometric,`ANNS.ChapterIII.SupportDuality.six_top,`ANNS.ChapterIII.SupportDuality.six_of_currents,`ANNS.ChapterIII.SupportDuality.currentImage_iff,`ANNS.ChapterIII.SupportDuality.testImage_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.ordinaryCurrent_bijective
    [`ANNS.ChapterIII.SupportDuality.dualLFToCurrent,`ANNS.ChapterIII.SupportDuality.lfCurrentEquiv,`ANNS.ChapterIII.SupportDuality.ordinaryComparison_class,`ANNS.ChapterIII.SupportDuality.integrate_insert] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.supportedCurrent_bijective
    [`ANNS.ChapterIII.SupportDuality.dualGlobalToCurrent,`ANNS.ChapterIII.SupportDuality.globalCurrentEquiv,`ANNS.ChapterIII.SupportDuality.compactComparison_class,`ANNS.ChapterIII.SupportDuality.integrate_flip_insert] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.duality_six
    [`ANNS.ChapterIII.SupportDuality.ordinaryCurrent_bijective,`ANNS.ChapterIII.SupportDuality.supportedCurrent_bijective,`ANNS.ChapterIII.SupportDuality.six_of_currents] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.six_top
    [`ANNS.ChapterIII.SupportDuality.duality_last,`ANNS.ChapterIII.SupportDuality.nextIso_top,`ANNS.ChapterIII.SupportDuality.currentImage_top,`ANNS.ChapterIII.SupportDuality.testImage_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.theorem_2_132_manifold
    [`ANNS.ChapterIII.SupportDuality.theorem_2_132_bundle,`ANNS.ChapterIII.SupportDuality.serre_duality] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.iotaC_change
    [`ANNS.ChapterIII.SupportDuality.iota_change,`ANNS.ChapterIII.SupportDuality.pairing_metric] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.currentOnLF_change
    [`ANNS.ChapterIII.SupportDuality.toBundleCurrent_change,`ANNS.ChapterIII.SupportDuality.toBundleCurrent_bijective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
