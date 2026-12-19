import ANNS.ChapterIII.FlatHodgeDecomposition
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.hodge_cycles
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.metric_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.sheafComparison
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.parallelSections
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.corollary_2_126
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.pureMap_range
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.number_symmetry
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.lower_power
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.wedge_harmonic
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singularComparison
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singular_hodge_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.odd_betti_even
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singular_power_ne_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.kahlerClass_value
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.diagonal_pos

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.hodge_cycles
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.reduce_step,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.closed_anti_split,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.metric_independent
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.pure_independent,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.pure_difference,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_125,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.sheafComparison
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.resolution,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.groupEquiv,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.on_ball,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial.primitive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.parallelSections
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.parallel_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.parallel_of_closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.corollary_2_126
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.sheafComparison,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.symmetry,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.decomposition,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.metric_independent,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.pureMap_range
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.pureMap_value,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.pureMap,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.number_symmetry
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.scalarSymmetry,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.conjugateScalar,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.lower_power
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.down_up,`ANNS.ChapterIII.Bidegree.FiberHodge.Λ_L] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.wedge_harmonic
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.wedge_anti,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.raise_hol] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singularComparison
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.scalar_rank,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.sheafComparison,`ANNS.ChapterII.LocalDeRham.constantsSingular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singular_hodge_sum
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singularComparison,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.hodge_sum,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.decomposition,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.odd_betti_even
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.odd_row,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.number_symmetry,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.betti_eq,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singular_power_ne_zero
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.kahlerClass_ne_zero,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.power_ne_zero,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.wedge_harmonic,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.kahlerClass_value
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.pureMap_value,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.omegaHarmonic,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.diagonal_pos
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.dolPower_ne_zero,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.omegaPower_ne_zero,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
