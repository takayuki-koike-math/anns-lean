import ANNS.ChapterIII.ConvexSpaces
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.convex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.andreotti_grauert
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.equal_values
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.contraction
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.exceptional_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.intrinsic_rossi
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.rossi_small
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.normalized_convex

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.convex
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.one_convex] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.equal_values
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.convex] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.contraction
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.strong_iff_first,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.andreotti_grauert] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.exceptional_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.degree_one_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.criterion] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.intrinsic_rossi
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.strong_iff_contraction,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.rossi] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.rossi_small
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.rossi] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
