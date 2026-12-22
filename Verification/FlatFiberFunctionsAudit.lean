import ANNS.ChapterIII.FlatFiberFunctions
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.FiberExpansion.Line.classification
#print axioms ANNS.ChapterIII.FiberExpansion.Line.trivialization
#print axioms ANNS.ChapterIII.FiberExpansion.Line.infiniteIso
#print axioms ANNS.ChapterIII.FiberExpansion.Line.finiteIso
#print axioms ANNS.ChapterIII.FiberExpansion.Line.Represents.iso
#print axioms ANNS.ChapterIII.FiberExpansion.Section.factor
#print axioms ANNS.ChapterIII.FiberExpansion.Section.vanish
#print axioms ANNS.ChapterIII.FiberExpansion.Line.Represents.embedding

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
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.classification
    [`ANNS.ChapterIII.FiberExpansion.Line.infiniteIso,`ANNS.ChapterIII.FiberExpansion.Line.finiteIso,`ANNS.ChapterIII.FiberExpansion.Line.trivialization,`ANNS.ChapterIII.FiberExpansion.Line.infiniteIso_apply,`ANNS.ChapterIII.FiberExpansion.Line.finiteIso_apply] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.trivialization
    [`ANNS.ChapterIII.FiberExpansion.preconnected_normalize,`ANNS.ChapterIII.FiberExpansion.Line.Represents.order] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.infiniteIso
    [`ANNS.ChapterIII.FiberExpansion.Line.constIso,`ANNS.ChapterIII.FiberExpansion.Scalar.zeroIso] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.finiteIso
    [`ANNS.ChapterIII.FiberExpansion.Line.Represents.iso,`ANNS.ChapterIII.FiberExpansion.Scalar.zeroIso,`ANNS.ChapterIII.FiberExpansion.Line.Trivializes.normalized] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.Represents.iso
    [`ANNS.ChapterIII.FiberExpansion.Line.Represents.embedding,`ANNS.ChapterIII.FiberExpansion.Line.Represents.surjective,`ANNS.ChapterIII.FiberExpansion.Section.factor] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Section.factor
    [`ANNS.ChapterIII.FiberExpansion.Section.fixed_fiber,`ANNS.ChapterIII.FiberExpansion.Section.on_powers,`ANNS.ChapterIII.FiberExpansion.Section.support] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Section.vanish
    [`ANNS.ChapterIII.FiberExpansion.Section.terms_hol,`ANNS.ChapterIII.FiberExpansion.Section.transition_law] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FiberExpansion.Line.Represents.embedding
    [`ANNS.ChapterIII.FiberExpansion.Line.Represents.detects] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
