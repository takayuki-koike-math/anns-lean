import ANNS.ChapterIII.OhsawaRungeTheorem
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Ohsawa.theorem_2_194
#print axioms ANNS.ChapterIII.Ohsawa.divisor_sequence
#print axioms ANNS.ChapterIII.Ohsawa.uniform_approximation
#print axioms ANNS.ChapterIII.Ohsawa.runge_inverse
#print axioms ANNS.ChapterIII.Ohsawa.sectionEquiv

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
  checkReferences `ANNS.ChapterIII.Ohsawa.theorem_2_194
    [`ANNS.ChapterIII.Ohsawa.asScalar_inducing,`ANNS.ChapterIII.Ohsawa.divisor_sequence,`ANNS.ChapterIII.Ohsawa.runge_compute,`ANNS.ChapterIII.Ohsawa.intrinsic_tendsto] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.divisor_sequence
    [`ANNS.ChapterIII.Ohsawa.approx_sequence,`ANNS.ChapterIII.Ohsawa.divisor_approximation,`ANNS.ChapterIII.Ohsawa.divisor_zeros,`ANNS.ChapterIII.Ohsawa.uniform_approximation] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.uniform_approximation
    [`ANNS.ChapterIII.Ohsawa.prepare,`ANNS.ChapterIII.Ohsawa.uniform_power,`ANNS.ChapterIII.Ohsawa.uniform_small,`ANNS.ChapterIII.Ohsawa.mean_square,`ANNS.ChapterIII.Ohsawa.power_decay,`ANNS.ChapterIII.Ohsawa.solve_power,`ANNS.ChapterIII.Ohsawa.line_solution] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.runge_inverse
    [`ANNS.ChapterIII.Ohsawa.runge_compute,`ANNS.ChapterIII.Ohsawa.compare_compute,`ANNS.ChapterIII.Ohsawa.canonical_compute,`ANNS.ChapterIII.Ohsawa.divide_inverse] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Ohsawa.sectionEquiv
    [`ANNS.ChapterIII.Ohsawa.compare_injective,`ANNS.ChapterIII.Ohsawa.compare_surjective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
