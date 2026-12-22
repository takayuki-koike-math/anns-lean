import ANNS.ChapterIII.StrongBoundaries
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.bumping
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.restrictions
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.Expansion.restriction_step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.Expansion.restriction_final
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.locally_free
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.quotient
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.finite_leray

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.bumping
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.expand_of_definer] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.restrictions
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.bumpable] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.Expansion.restriction_step
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.surjective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.bijective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.locally_free
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.finite_of_bumpable] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.quotient
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.quotient] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
