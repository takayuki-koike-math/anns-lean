import ANNS.ChapterIII.OkaCartanSpaces
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.definition_2_157
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.stein_iff_oka
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165_A
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165_B
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.cartan_compact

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.definition_2_157
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.mem_hull_iff_sup,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.continuous_normValue] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.stein_iff_oka
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.reduced_hull_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.lift_reduced_global,`Oka.Stein.Thickening.map_surjective,`Oka.Grauert.Convexity.stein_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinSpace.oka,`ANNS.ChapterIII.Cartan.ab] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165_A
    [`ANNS.ChapterIII.Cartan.compact_generation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.reduced_hull_subset,`ANNS.ChapterIII.Cartan.spans_of_generates] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165_B
    [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.Cartan.vanishing_iff,`ANNS.ChapterII.Underlying.compare] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.cartan_compact
    [`Oka.Stein.Thickening.compact_theoremA] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
