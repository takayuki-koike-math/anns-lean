import ANNS.ChapterIII.SiuAnalyticity
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.SiuLevels.surface_series
#print axioms ANNS.ChapterIII.SiuLevels.theorem_2_103_loci
#print axioms ANNS.ChapterIII.SiuLevels.theorem_2_103_sources
#print axioms ANNS.ChapterIII.SiuLevels.prime_data
#print axioms ANNS.ChapterIII.SiuLevels.atlas_analytic
#print axioms ANNS.ChapterIII.SiuLevels.rate_iff
#print axioms ANNS.ChapterIII.SiuLevels.obstruction_analytic
#print axioms ANNS.ChapterIII.SiuLevels.theorem_2_103_general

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
  checkReferences `ANNS.ChapterIII.SiuLevels.surface_series
    [`ANNS.ChapterIII.SiuLevels.surface,`ANNS.ChapterIII.SiuLevels.analytic_input,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_surface,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.small_family] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.theorem_2_103_loci
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.unique_potential,`ANNS.ChapterIII.SiuLevels.manifold_loci,`ANNS.ChapterIII.SiuLevels.atlas_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.theorem_2_103_sources
    [`ANNS.ChapterIII.SiuLevels.theorem_2_103_terms,`ANNS.ChapterIII.SiuLevels.analytic_input,`ANNS.ChapterIII.SiuLevels.manifold_level,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.with_given_terms] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.prime_data
    [`ANNS.ChapterIII.SiuLevels.all_levels,`ANNS.ChapterIII.SiuLevels.manifold_level,`ANNS.ChapterIII.SiuLevels.atlas_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.atlas_analytic
    [`ANNS.ChapterIII.SiuLevels.chart_analytic,`ANNS.ChapterIII.SiuLevels.euclidean,`ANNS.ChapterIII.SiuLevels.rate_iff,`ANNS.ChapterIII.SiuLevels.obstruction_analytic,`ANNS.ChapterIII.SiuLevels.nonintegrable_analytic,`Oka.Grauert.AnalyticSets.arbitrary] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.rate_iff
    [`ANNS.ChapterIII.SiuLevels.choose_dimension,`ANNS.ChapterIII.SiuLevels.test_diverges,`ANNS.ChapterIII.SiuLevels.test_converges,`ANNS.ChapterIII.SiuLevels.power_at,`ANNS.ChapterIII.SiuLevels.last_power,`ANNS.ChapterIII.SiuLevels.lower_barrier,`ANNS.ChapterIII.SiuLevels.upper_barrier] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.obstruction_analytic
    [`ANNS.ChapterIII.SiuLevels.nonintegrable_analytic,`ANNS.ChapterIII.SiuLevels.test_psh,`ANNS.ChapterIII.SiuLevels.peak_psh,`ANNS.ChapterIII.SiuLevels.step_exists] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.theorem_2_103_general
    [`ANNS.ChapterIII.SiuLevels.analytic_input,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_of_analyticity] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
