import ANNS.ChapterIII.SerreDualTopology
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.SupportDuality.six_of_currents
#print axioms ANNS.ChapterIII.SupportDuality.iota_open
#print axioms ANNS.ChapterIII.SupportDuality.ordinary_schwartz
#print axioms ANNS.ChapterIII.SupportDuality.continuous_iota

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
  checkReferences `ANNS.ChapterIII.SupportDuality.six_of_currents
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.theorem_2_132_of_comparison,`ANNS.ChapterIII.SupportDuality.iota_open,`ANNS.ChapterIII.SupportDuality.continuous_iota] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.iota_open
    [`ANNS.ChapterIII.SupportDuality.iota_lifts,`ANNS.ChapterIII.SupportDuality.open_pair,`ANNS.ChapterIII.SupportDuality.stageClass_cover,`ANNS.ChapterIII.SupportDuality.liftsPolars_of_cover] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.ordinary_schwartz
    [`ANNS.ChapterIII.SupportDuality.cycles_schwartz,`ANNS.ChapterIII.SupportDuality.open_smooth_schwartz,`ANNS.ChapterIII.SupportDuality.IsSchwartz.quotient] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SupportDuality.continuous_iota
    [`ANNS.ChapterIII.SupportDuality.continuous_global_dual,`ANNS.ChapterIII.SupportDuality.cycles_boundedLifts,`ANNS.ChapterIII.SupportDuality.continuous_of_pullback] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
