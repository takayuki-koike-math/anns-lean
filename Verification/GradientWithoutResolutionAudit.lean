import ANNS.ChapterIII.GradientWithoutResolution
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.GradientGraph.theorem_2_57
#print axioms ANNS.ChapterIII.GradientGraph.holomorphic
#print axioms ANNS.ChapterIII.GradientGraph.smooth_witness
#print axioms ANNS.ChapterIII.GradientGraph.holomorphic_squares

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
  checkReferences `ANNS.ChapterIII.GradientGraph.theorem_2_57
    [`ANNS.ChapterIII.GradientGraph.formula_164,`ANNS.ChapterIII.GradientGraph.local_real,`ANNS.ChapterIII.GradientGraph.real_slice,`ANNS.ChapterIII.GradientGraph.holomorphic,`ANNS.ChapterIII.GradientGraph.over_zero] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.Gradient.PrincipalResolution]
  checkReferences `ANNS.ChapterIII.GradientGraph.holomorphic
    [`ANNS.ChapterIII.GradientGraph.scalar_order,`ANNS.ChapterIII.GradientGraph.power_bound,`ANNS.ChapterIII.GradientGraph.zero_on_set,`ANNS.ChapterIII.GradientGraph.smooth_witness,`ANNS.ChapterIII.Gradient.compact_control] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.Gradient.PrincipalResolution]
  checkReferences `ANNS.ChapterIII.GradientGraph.smooth_witness
    [`ANNS.ChapterIII.GradientGraph.normalized_point,`ANNS.ChapterIII.GradientGraph.curve_germ,`ANNS.ChapterIII.GradientGraph.curve_prime] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.Gradient.PrincipalResolution]
  checkReferences `ANNS.ChapterIII.GradientGraph.holomorphic_squares
    [`ANNS.ChapterIII.GradientGraph.formula_164,`ANNS.ChapterIII.GradientGraph.holomorphic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.Gradient.PrincipalResolution]
