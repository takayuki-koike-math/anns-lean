import ANNS.ChapterIII.FlatFiberLimits
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.FiberExpansion.Line.asymptotic
#print axioms ANNS.ChapterIII.FiberExpansion.Line.intermediate
#print axioms ANNS.ChapterIII.FiberExpansion.Line.limit_boundary
#print axioms ANNS.ChapterIII.FiberExpansion.Line.critical_nonseparated
#print axioms ANNS.ChapterIII.FiberExpansion.Line.bundle_leray
#print axioms ANNS.ChapterIII.FiberExpansion.Line.quotient_coordinates
#print axioms ANNS.ChapterIII.FiberExpansion.Line.coeff_criterion
#print axioms ANNS.ChapterIII.FiberExpansion.Line.coeff_disk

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
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.asymptotic
    [`ANNS.ChapterIII.FiberExpansion.Line.asymptotic_zero,`ANNS.ChapterIII.FiberExpansion.Line.limit_boundary,`ANNS.ChapterIII.FiberExpansion.Line.critical_nonseparated,`ANNS.ChapterIII.FiberExpansion.Line.restricted_nonseparated] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.intermediate
    [`ANNS.ChapterIII.FiberExpansion.Line.intermediate_rate,`ANNS.ChapterIII.FiberExpansion.Line.disk_threshold,`ANNS.ChapterIII.FiberExpansion.Line.restricted_nonseparated] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.limit_boundary
    [`ANNS.ChapterIII.FiberExpansion.Line.trunc_boundary,`ANNS.ChapterIII.FiberExpansion.Line.convergence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.critical_nonseparated
    [`ANNS.ChapterIII.FiberExpansion.Line.project_critical,`ANNS.ChapterIII.FiberExpansion.Line.nonseparated_of_limit,`ANNS.ChapterIII.FiberExpansion.Scalar.nonclosed] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.bundle_leray
    [`ANNS.ChapterIII.FiberExpansion.Line.leray,`ANNS.ChapterIII.FiberExpansion.Line.patch_stein,`ANNS.ChapterIII.FiberExpansion.Line.stein_base,`ANNS.ChapterIII.FiberExpansion.PlaneOpen.stein] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.quotient_coordinates
    [`ANNS.ChapterIII.FiberExpansion.Line.project_quotient,`ANNS.ChapterIII.FiberExpansion.Line.bundle_leray] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.coeff_criterion
    [`ANNS.ChapterIII.FiberExpansion.Line.represented_of_leray,`ANNS.ChapterIII.FiberExpansion.Line.vanishing_criterion] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.coeff_disk
    [`ANNS.ChapterIII.FiberExpansion.Line.class_disc,`ANNS.ChapterIII.FiberExpansion.Line.represented] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
