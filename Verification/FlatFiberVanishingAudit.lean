import ANNS.ChapterIII.FlatFiberVanishing
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.FiberExpansion.Line.class_full
#print axioms ANNS.ChapterIII.FiberExpansion.Line.class_plane
#print axioms ANNS.ChapterIII.FiberExpansion.Line.class_star
#print axioms ANNS.ChapterIII.FiberExpansion.Line.class_disc
#print axioms ANNS.ChapterIII.FiberExpansion.Line.power_picard
#print axioms ANNS.ChapterIII.FiberExpansion.Line.alpha_picard
#print axioms ANNS.ChapterIII.FiberExpansion.Line.coefficient_restriction
#print axioms ANNS.ChapterIII.FiberExpansion.Line.represented_of_leray
#print axioms ANNS.ChapterIII.FiberExpansion.Overlap.converges
#print axioms ANNS.ChapterIII.FiberExpansion.Overlap.intrinsic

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
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.class_full
    [`ANNS.ChapterIII.FiberExpansion.Line.same_class_criterion,`ANNS.ChapterIII.FiberExpansion.Line.vanishes,`ANNS.ChapterIII.FiberExpansion.Line.first_zero,`ANNS.ChapterIII.FiberExpansion.Line.allZero_iff,`ANNS.ChapterIII.FiberExpansion.Overlap.Cocycle.coefficient_zero,`ANNS.ChapterIII.FiberExpansion.Overlap.converges] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.class_plane
    [`ANNS.ChapterIII.FiberExpansion.Line.same_class_criterion,`ANNS.ChapterIII.FiberExpansion.Overlap.Inside.plane] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.class_star
    [`ANNS.ChapterIII.FiberExpansion.Line.same_class_criterion,`ANNS.ChapterIII.FiberExpansion.Overlap.Inside.punctured] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.class_disc
    [`ANNS.ChapterIII.FiberExpansion.Line.vanishing_criterion,`ANNS.ChapterIII.FiberExpansion.Line.vanishes_iff,`ANNS.ChapterIII.FiberExpansion.Line.first_restrict,`ANNS.ChapterIII.FiberExpansion.Overlap.Inside.disk,`ANNS.ChapterIII.FiberExpansion.UnionOne.derived_restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.power_picard
    [`ANNS.ChapterIII.FiberExpansion.Twist.power_class] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.alpha_picard
    [`ANNS.ChapterIII.FiberExpansion.Line.picard_character,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_injective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.coefficient_restriction
    [`ANNS.ChapterIII.FiberExpansion.Line.coefficient_apply,`ANNS.ChapterIII.FiberExpansion.Line.coeff_restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.represented_of_leray
    [`ANNS.ChapterIII.FiberExpansion.UnionOne.into_surj] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Overlap.converges
    [`ANNS.ChapterIII.FiberExpansion.Overlap.Shrink.control,`ANNS.ChapterIII.FiberExpansion.Overlap.Shrink.Controlled.positive,`ANNS.ChapterIII.FiberExpansion.Overlap.Shrink.Controlled.negative,`ANNS.ChapterIII.FiberExpansion.Overlap.SomePatch.shrink] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Overlap.intrinsic
    [`ANNS.ChapterIII.FiberExpansion.Rate.Data.equivalent] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
