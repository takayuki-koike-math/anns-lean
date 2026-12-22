import ANNS.ChapterIII.RegularWeilCurrent
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.RegularIntegration.proper_iff
#print axioms ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.slices
#print axioms ANNS.ChapterIII.RegularIntegration.ordinary_active
#print axioms ANNS.ChapterIII.RegularIntegration.remark_2_98_hom
#print axioms ANNS.ChapterIII.RegularIntegration.remark_2_98
#print axioms ANNS.ChapterIII.RegularIntegration.divisor_eq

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
  checkReferences `ANNS.ChapterIII.RegularIntegration.proper_iff
    [`ANNS.ChapterIII.RegularIntegration.of_source_integral,`ANNS.ChapterIII.RegularIntegration.source_eq_integral,`ANNS.ChapterIII.RegularIntegration.Match.compare] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.slices
    [`ANNS.ChapterIII.RegularIntegration.slices_formula,`ANNS.ChapterIII.RegularIntegration.Param.slices,`ANNS.ChapterIII.RegularIntegration.Sheet.signed_area] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.ordinary_active
    [`ANNS.ChapterIII.RegularIntegration.ordinary_prime,`ANNS.ChapterIII.RegularIntegration.transverse_ae,`ANNS.ChapterIII.RegularIntegration.projected_null] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.remark_2_98_hom
    [`ANNS.ChapterIII.RegularIntegration.divisor_formula,`ANNS.ChapterIII.RegularIntegration.divisor_formula_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.remark_2_98
    [`ANNS.ChapterIII.RegularIntegration.divisor_integral,`ANNS.ChapterIII.RegularIntegration.prime_integral,`ANNS.ChapterIII.RegularIntegration.regular_integral] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.RegularIntegration.divisor_eq
    [`ANNS.ChapterIII.RegularIntegration.prime_eq,`ANNS.ChapterIII.RegularIntegration.of_source_integral] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
