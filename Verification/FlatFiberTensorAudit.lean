import ANNS.ChapterIII.FlatFiberTensor
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.FiberExpansion.Line.equation_246
#print axioms ANNS.ChapterIII.FiberExpansion.Line.equation_246_pure
#print axioms ANNS.ChapterIII.FiberExpansion.Line.equation_246_restrict
#print axioms ANNS.ChapterIII.FiberExpansion.Line.equation_246_symm_restrict
#print axioms ANNS.ChapterIII.FiberExpansion.Line.lattice_product
#print axioms ANNS.ChapterIII.FiberExpansion.Line.lattice_disc
#print axioms ANNS.ChapterIII.FiberExpansion.Line.separated_infinite_iff_torsion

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
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.equation_246
    [`ANNS.ChapterIII.FiberExpansion.Line.periodicIso,`ANNS.ChapterIII.FiberExpansion.Line.functionClass_bijective,`ANNS.ChapterIII.FiberExpansion.Line.functionCycle_continuous] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.equation_246_pure
    [`ANNS.ChapterIII.FiberExpansion.Line.equation_246] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.equation_246_restrict
    [`ANNS.ChapterIII.FiberExpansion.Line.cup_restrict,`ANNS.ChapterIII.FiberExpansion.Line.power_agrees] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.equation_246_symm_restrict
    [`ANNS.ChapterIII.FiberExpansion.Line.equation_246_restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.lattice_product
    [`ANNS.ChapterIII.FiberExpansion.Line.product_of_good,`ANNS.ChapterIII.FiberExpansion.Line.equation_246] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.lattice_disc
    [`ANNS.ChapterIII.FiberExpansion.Line.torsion_dimension,`ANNS.ChapterIII.FiberExpansion.Line.disc_alternatives] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.separated_infinite_iff_torsion
    [`ANNS.ChapterIII.FiberExpansion.Line.disc_classification] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
