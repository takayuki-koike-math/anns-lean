import ANNS.ChapterIII.SteinVanishing
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155
#print axioms ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155_forms
#print axioms ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155_currents
#print axioms ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.solve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.complete_leray
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.ball_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.stein_iff
#print axioms ANNS.ChapterIII.QConvexity.strong_one_stein
#print axioms ANNS.ChapterIII.QConvexity.RealModel.surface_stein
#print axioms ANNS.ChapterIII.GrauertTorus.counterexample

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.complete_locally_free,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.complete_cartan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155_forms
    [`ANNS.ChapterIII.ComplexGeometry.SteinDolbeault.forms,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.vanishing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.stein_of_complete] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.theorem_2_155_currents
    [`ANNS.ChapterIII.ComplexGeometry.SteinDolbeault.currents,`ANNS.ChapterIII.ComplexGeometry.SteinDolbeault.forms] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CompleteDolbeault.solve
    [`ANNS.ChapterIII.ComplexGeometry.SteinDolbeault.solve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.complete_leray
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.stein_leray] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.stein_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.complete_of_stein,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.stein_of_complete] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.QConvexity.strong_one_stein
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.stein_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.counterexample
    [`ANNS.ChapterIII.QConvexity.strong_one_stein] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
