import ANNS.ChapterIII.CurvatureWeights
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_shift
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.shifts_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_iff_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_iff_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.semipositive_iff_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.positive_iff_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_pluri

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_shift
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_change,`ANNS.ChapterIII.Pluriharmonic.Punctured.branch_analytic,`ANNS.ChapterIII.ComplexGeometry.Atlas.Good.real_pluri,`ANNS.ChapterIII.ComplexGeometry.Atlas.PluriharmonicAt.congr] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.LocalPotentials]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.shifts_psh
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_shift,`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_84] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.LocalPotentials]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_iff_curvature
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_of_weight,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_coordinates,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.matrix_test,`ANNS.ChapterIII.Plurisubharmonic.proposition_2_81,`ANNS.ChapterIII.Bidegree.lemma_1_7_iii] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.LocalPotentials]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_iff_curvature
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.curvature_of_weight,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_coordinates,`ANNS.ChapterIII.Plurisubharmonic.Strict.strict_form] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.LocalPotentials]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.semipositive_iff_cover
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_iff_curvature,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.psh_transfer,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.shifts_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.LocalPotentials]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.positive_iff_cover
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_iff_curvature,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.strict_transfer,`ANNS.ChapterIII.Plurisubharmonic.Strict.StrictAt.add] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.LocalPotentials]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_pluri
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.logTransition_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.weight_shift,`ANNS.ChapterIII.ComplexGeometry.Atlas.pluri_chart_on] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.LocalPotentials]
