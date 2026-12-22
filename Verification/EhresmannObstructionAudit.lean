import ANNS.ChapterIII.EhresmannObstruction
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.EllipticVariation.exercise_3_1
#print axioms ANNS.ChapterIII.EllipticVariation.glued_lift
#print axioms ANNS.ChapterIII.EllipticVariation.no_lift
#print axioms ANNS.ChapterIII.EllipticVariation.PeriodRule.zero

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
  checkReferences `ANNS.ChapterIII.EllipticVariation.exercise_3_1
    [`ANNS.ChapterIII.EllipticVariation.submersion,`ANNS.ChapterIII.EllipticVariation.local_lift,`ANNS.ChapterIII.EllipticVariation.glued_lift,`ANNS.ChapterIII.EllipticVariation.no_full_preimage] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.EllipticVariation.glued_lift
    [`ANNS.ChapterIII.EllipticVariation.choose_weights,`ANNS.ChapterIII.EllipticVariation.smooth_section,`ANNS.ChapterIII.EllipticVariation.push_glue,`ANNS.ChapterIII.EllipticVariation.glue_obstruction,`ANNS.ChapterIII.partition_nonnegative] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.EllipticVariation.no_lift
    [`ANNS.ChapterIII.EllipticVariation.speed_zero,`ANNS.ChapterIII.EllipticVariation.vertical_period,`ANNS.ChapterIII.EllipticVariation.vertical_analytic,`ANNS.ChapterIII.EllipticVariation.read_change] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.EllipticVariation.PeriodRule.zero
    [`ANNS.ChapterIII.EllipticVariation.periodic_bounded,`ANNS.ChapterIII.EllipticVariation.integer_period,`Differentiable.apply_eq_apply_of_bounded] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
