import ANNS.ChapterIII.KazamaComparison
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Kazama.Suspension.BaseCurve.kazama_of_norm
#print axioms ANNS.ChapterIII.Kazama.Suspension.BaseCurve.pullDerived_one
#print axioms ANNS.ChapterIII.Kazama.Suspension.hausdorff_one_iff
#print axioms ANNS.ChapterIII.Kazama.Suspension.one_coinduced
#print axioms ANNS.ChapterIII.Kazama.Suspension.sheafOne_natural
#print axioms ANNS.ChapterIII.Kazama.Suspension.sheafZero_natural
#print axioms ANNS.ChapterIII.Kazama.Suspension.germ_isomorphisms
#print axioms ANNS.ChapterIII.Kazama.Suspension.coefficient_rep
#print axioms ANNS.ChapterIII.Kazama.Factorial.strict_implication
#print axioms ANNS.ChapterIII.Kazama.residual_zero
#print axioms ANNS.ChapterIII.Kazama.Suspension.reduce_to_seam
#print axioms ANNS.ChapterIII.Kazama.Suspension.seam_outside
#print axioms ANNS.ChapterIII.Kazama.Potentials.lift_on_open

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
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.BaseCurve.kazama_of_norm
    [`ANNS.ChapterIII.Kazama.Suspension.BaseCurve.kazama,`ANNS.ChapterIII.Kazama.Suspension.higher,`ANNS.ChapterIII.Kazama.Suspension.sheaf_dichotomy,`ANNS.ChapterIII.Kazama.Suspension.BaseCurve.pullDerived_iso] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.hausdorff_one_iff
    [`ANNS.ChapterIII.Kazama.Suspension.sheafOne] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.coefficient_rep
    [`ANNS.ChapterIII.Kazama.Suspension.discGerm_rep,`ANNS.ChapterIII.Kazama.Suspension.germCoefficient_tube] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.reduce_to_seam
    [`ANNS.ChapterIII.Kazama.Suspension.BaseCurve.classesEquiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Kazama.Suspension.seam_outside
    [`ANNS.ChapterIII.Kazama.Euler.unsolvable] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
