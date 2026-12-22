import ANNS.ChapterIII.OhsawaLefschetz
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Ohsawa.remark_2_196
#print axioms ANNS.ChapterIII.Ohsawa.lefschetz_2_196
#print axioms ANNS.ChapterIII.Ohsawa.outside_top_zero
#print axioms ANNS.ChapterIII.Ohsawa.ClosedRange.vanish_top
#print axioms ANNS.ChapterIII.Ohsawa.divisor_exhaustion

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
  checkReferences `ANNS.ChapterIII.Ohsawa.remark_2_196
    [`ANNS.ChapterIII.Ohsawa.divisor_exhaustion,`ANNS.ChapterIII.Ohsawa.outside_compact_holomorphic,`ANNS.ChapterIII.Ohsawa.outside_top_zero,`ANNS.ChapterIII.Ohsawa.outside_lefschetz] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.lefschetz_2_196
    [`ANNS.ChapterIII.Ohsawa.compactLefschetz,`ANNS.ChapterIII.Ohsawa.omegaWedge,`ANNS.ChapterIII.Ohsawa.outside_lefschetz] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.outside_top_zero
    [`ANNS.ChapterIII.Ohsawa.StrictEnd.vanish,`ANNS.ChapterIII.Ohsawa.outside_noncompact,`ANNS.ChapterIII.Ohsawa.ClosedRange.vanish_top,`ANNS.ChapterIII.Ohsawa.StrictEnd.finite_dol] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.ClosedRange.vanish_top
    [`ANNS.ChapterIII.Ohsawa.ClosedRange.damp_smooth_l2,`ANNS.ChapterIII.Ohsawa.ClosedRange.smooth_top,`ANNS.ChapterIII.Ohsawa.ClosedRange.primitive_of_positive_somewhere] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.divisor_exhaustion
    [`ANNS.ChapterIII.Ohsawa.normalizedLog_lower,`ANNS.ChapterIII.Ohsawa.normalized_near,`ANNS.ChapterIII.Ohsawa.normalized_end_aux] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
