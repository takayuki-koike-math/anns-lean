import ANNS.ChapterIII.ComplexMaximumPrinciple
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_91
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.constant_real
#print axioms ANNS.ChapterIII.Plurisubharmonic.Maximum.analytic_germ
#print axioms ANNS.ChapterIII.Plurisubharmonic.Maximum.prime_zero
#print axioms ANNS.ChapterIII.Plurisubharmonic.Maximum.projected_peak
#print axioms ANNS.ChapterIII.Plurisubharmonic.Maximum.sheet_peak
#print axioms ANNS.ChapterIII.Plurisubharmonic.Maximum.incidence_family
#print axioms ANNS.ChapterIII.Plurisubharmonic.Maximum.DiskFamily.psh_boundary
#print axioms ANNS.ChapterIII.Plurisubharmonic.Maximum.no_peak
#print axioms ANNS.ChapterIII.Plurisubharmonic.Psh.maximum_ball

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90_germ,`ANNS.ChapterIII.Plurisubharmonic.Space.PshAt.local_maximum,`ANNS.ChapterIII.Plurisubharmonic.Maximum.analytic_germ] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_91
    [`ANNS.ChapterIII.Plurisubharmonic.Space.PshOn.compact_constant,`ANNS.ChapterIII.Plurisubharmonic.Space.PshOn.maximum,`ANNS.ChapterIII.ComplexGeometry.Atlas.propagate_peak,`ANNS.ChapterIII.Plurisubharmonic.Maximum.analytic_germ] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.constant_real
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_91] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Maximum.analytic_germ
    [`Oka.Third.split_nonprime,`Oka.HolGerm.noetherian,`ANNS.ChapterIII.Plurisubharmonic.Maximum.prime_at] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Maximum.prime_zero
    [`ANNS.ChapterIII.Parametrization.theorem_2_43,`ANNS.ChapterIII.Plurisubharmonic.Mollifier.decreasing_approximation,`ANNS.ChapterIII.Plurisubharmonic.Maximum.projected_peak] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Maximum.projected_peak
    [`ANNS.ChapterIII.Plurisubharmonic.Maximum.disk_family,`ANNS.ChapterIII.Plurisubharmonic.Maximum.DiskFamily.psh_boundary,`ANNS.ChapterIII.Plurisubharmonic.Maximum.sheet_peak] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Maximum.sheet_peak
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.maximum,`ANNS.ChapterIII.Parametrization.Parametrized.dense,`ANNS.ChapterIII.Parametrization.RegularProjection.inclusion] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Maximum.incidence_family
    [`ANNS.ChapterIII.Plurisubharmonic.Maximum.incidence_compact,`ANNS.ChapterIII.Parametrization.proper_projection] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Maximum.DiskFamily.psh_boundary
    [`ANNS.ChapterIII.Plurisubharmonic.Maximum.DiskFamily.common_boundary,`ANNS.ChapterIII.Plurisubharmonic.Maximum.DiskFamily.real_boundary,`ANNS.ChapterIII.Plurisubharmonic.Maximum.no_peak] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Maximum.no_peak
    [`ANNS.ChapterIII.Plurisubharmonic.Maximum.arc_mean,`ANNS.ChapterIII.Plurisubharmonic.proposition_2_83,`ANNS.ChapterIII.Plurisubharmonic.Maximum.barrier_mean,`ANNS.OneVariable.circle_norm] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Psh.maximum_ball
    [`ANNS.ChapterIII.Plurisubharmonic.unique_ae,`ANNS.ChapterIII.Plurisubharmonic.Psh.finite_ball,`MeasureTheory.integral_eq_iff_of_ae_le] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
