import ANNS.ChapterIII.PlurisubharmonicCurrents
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Plurisubharmonic.formula_171_finite
#print axioms ANNS.ChapterIII.Plurisubharmonic.proposition_2_82_L1
#print axioms ANNS.ChapterIII.Plurisubharmonic.Representation.positive_iff
#print axioms ANNS.ChapterIII.Plurisubharmonic.Representation.iddbar_current
#print axioms ANNS.ChapterIII.Plurisubharmonic.Representation.current_criterion
#print axioms ANNS.ChapterIII.Plurisubharmonic.Representation.psh_current
#print axioms ANNS.ChapterIII.Plurisubharmonic.Representation.proposition_2_82
#print axioms ANNS.ChapterIII.Plurisubharmonic.proposition_2_83
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.psh_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.integrable_coords
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_84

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
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.formula_171_finite
    [`ANNS.ChapterIII.Plurisubharmonic.formula_171,`ANNS.ChapterIII.Plurisubharmonic.recover] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.proposition_2_82_L1
    [`ANNS.ChapterIII.Plurisubharmonic.Psh.finite_ball,`ANNS.ChapterIII.Plurisubharmonic.Psh.ball_cut] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Representation.positive_iff
    [`riesz_extension,`RealRMK.integral_rieszMeasure,`ANNS.ChapterIII.Plurisubharmonic.Representation.majorant] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Representation.iddbar_current
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.entries,`ANNS.ChapterIII.Bidegree.onCurrents] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Representation.current_criterion
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.positive_iff,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.semipositive_iff_lines,`ANNS.ChapterIII.Plurisubharmonic.Representation.transpose_pair,`ANNS.ChapterIII.Plurisubharmonic.Representation.trace_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Representation.psh_current
    [`ANNS.ChapterIII.Plurisubharmonic.proposition_2_82_L1,`ANNS.ChapterIII.Plurisubharmonic.Representation.trace_ibp,`ANNS.ChapterIII.Plurisubharmonic.Representation.weak_of_psh,`ANNS.ChapterIII.Plurisubharmonic.Representation.approxOn_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Representation.proposition_2_82
    [`ANNS.ChapterIII.Plurisubharmonic.Representation.current_criterion,`ANNS.ChapterIII.Plurisubharmonic.Representation.weak_of_psh,`ANNS.ChapterIII.Plurisubharmonic.Representation.trace_convolve,`ANNS.ChapterIII.Plurisubharmonic.Mollifier.smooth_radius,`ANNS.ChapterIII.Plurisubharmonic.Mollifier.tendsto_ae,`ANNS.ChapterIII.Plurisubharmonic.unique_ae,`ANNS.ChapterIII.Plurisubharmonic.Representation.smooth_commute] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.proposition_2_83
    [`ANNS.ChapterIII.Plurisubharmonic.Mollifier.decreasing_approximation,`ANNS.ChapterIII.Plurisubharmonic.decreasing_pull,`ANNS.ChapterIII.Plurisubharmonic.smooth_pull] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.psh_cover
    [`ANNS.ChapterIII.Plurisubharmonic.proposition_2_83,`ANNS.ChapterIII.ComplexGeometry.Atlas.psh_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.integrable_coords
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.dense,`ANNS.ChapterIII.Plurisubharmonic.Psh.local_ball] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_84
    [`ANNS.ChapterIII.Plurisubharmonic.Mollifier.mean_fixed,`ANNS.ChapterIII.Plurisubharmonic.smooth_signs,`ANNS.ChapterIII.Plurisubharmonic.Mollifier.center_le] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
