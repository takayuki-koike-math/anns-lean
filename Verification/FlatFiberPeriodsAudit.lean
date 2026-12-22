import ANNS.ChapterIII.FlatFiberPeriods
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.FiberExpansion.Line.periodic_coefficient
#print axioms ANNS.ChapterIII.FiberExpansion.Line.pull_injective
#print axioms ANNS.ChapterIII.FiberExpansion.Line.cup_restrict
#print axioms ANNS.ChapterIII.FiberExpansion.Line.periodic_coord_eq
#print axioms ANNS.ChapterIII.FiberExpansion.Line.equation_241
#print axioms ANNS.ChapterIII.FiberExpansion.Scalar.globalClass_quotient
#print axioms ANNS.ChapterIII.FiberExpansion.Elliptic.dimension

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
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.periodic_coefficient
    [`ANNS.ChapterIII.FiberExpansion.Line.cup_coefficient,`ANNS.ChapterIII.FiberExpansion.Line.fiber_power] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.pull_injective
    [`ANNS.ChapterIII.FiberExpansion.Line.term_pull,`ANNS.ChapterIII.FiberExpansion.Line.cup_coefficient] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.cup_restrict
    [`ANNS.ChapterIII.FiberExpansion.Line.cup_apply,`ANNS.ChapterIII.FiberExpansion.Line.cup_cochain_restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.periodic_coord_eq
    [`ANNS.ChapterIII.FiberExpansion.Line.periodic_eq,`ANNS.ChapterIII.FiberExpansion.Line.coeff_periodic,`ANNS.ChapterIII.FiberExpansion.Line.coeff_ext,`ANNS.ChapterIII.FiberExpansion.Line.periodic_test] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.equation_241
    [`ANNS.ChapterIII.FiberExpansion.Line.off_order,`ANNS.ChapterIII.FiberExpansion.Elliptic.vanishing,`ANNS.ChapterIII.FiberExpansion.Elliptic.dimension] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Scalar.globalClass_quotient
    [`ANNS.ChapterIII.FiberExpansion.UnionOne.finite_quotient_map] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Elliptic.dimension
    [`ANNS.ChapterIII.FiberExpansion.Elliptic.dualDimension,`ANNS.ChapterIII.FiberExpansion.Elliptic.twistClass] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
