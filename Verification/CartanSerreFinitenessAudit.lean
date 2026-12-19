import ANNS.ChapterIII.CartanSerreFiniteness
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.theorem_2_174
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_of_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.linearComparison
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_hausdorff_of_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.comparison_quotient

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.theorem_2_174
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_hausdorff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_of_support,`Oka.Grauert.cartan_serre_support_thickening] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_of_support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.linearComparison,`ANNS.ChapterIII.Coherence.coherent_iff_oka] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.linearComparison
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.compare_smul,`ANNS.ChapterII.Underlying.compare] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_hausdorff_of_support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.module_hausdorff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_of_support] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.comparison_quotient
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.quotient_model,`ANNS.FiniteCodimension.closed_range_frechet,`ANNS.FiniteCodimension.cokernel_t2_frechet] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
