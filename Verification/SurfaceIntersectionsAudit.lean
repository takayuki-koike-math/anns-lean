import ANNS.ChapterIII.SurfaceIntersections
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.deformation_invariance
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.trace_change
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.trace_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_199
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.proposition_2_143
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.weighted_component
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.pair_curve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.cycleIntegral_divisor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.transverse_symmetry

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.deformation_invariance
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.line_deformation,`ANNS.ChapterII.ContinuousAtlas.pullLines_homotopic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.trace_change
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.trace_exact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_closed] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.trace_unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_unique] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.formula_199
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.integral_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_196,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.number_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.proposition_2_143
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.weighted,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.term_powers,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Transverse.span,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.orders,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.divisor_value] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.weighted_component
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.term_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.smooth_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.read_power] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.pair_curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.linePair_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.linearExtension_prime] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.cycleIntegral_divisor
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.cycleIntegral_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.Branch.integral_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.transverse_symmetry
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.prime_transverse,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.proposition_2_143,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.double_sum] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
