import ANNS.ChapterIII.DolbeaultHodge
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_120
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.orthogonal_split
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.decompose
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coexact_top
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.harmonic_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_harmonic
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_complex
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.harmonicSheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.closedRange
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.hausdorffTop
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.finiteDol
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.linearAdditive
#print axioms ANNS.ChapterIII.FrechetHodge.harmonic_surjective
#print axioms ANNS.ChapterIII.FrechetHodge.dual_harmonic
#print axioms ANNS.ChapterIII.FrechetHodge.decomposition
#print axioms ANNS.ChapterIII.FrechetHodge.coexact
#print axioms ANNS.ChapterIII.FrechetHodge.transpose
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.box_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.global_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.recover_cut
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.pairing_output
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.coefficient_output
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.solve_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.gram_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.local_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.regular_probes
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.solves
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.exists_pde
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.elliptic_system
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.head_scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.leading_scalar
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.laplace_symbol
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.hodge_symbol
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.pairing_columns
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.laplace_metric_symbol
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.sharp_spec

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_120
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.orthogonal_split,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.unique_harmonic,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_harmonic,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.orthogonal_split
    [`ANNS.ChapterIII.FrechetHodge.direct_sum,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.box_regular,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_complex,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.decompose
    [`ANNS.ChapterIII.FrechetHodge.decomposition,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.box_regular,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coexact_top
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dagger] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.harmonic_bijective
    [`ANNS.ChapterIII.FrechetHodge.harmonicIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.box_regular,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_harmonic
    [`ANNS.ChapterIII.FrechetHodge.harmonic_finite,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_complex,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_complex
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.finiteTop,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.harmonicSheaf
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.sheafComparison,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.harmonicIso,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.closedRange
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.hausdorffTop,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.hausdorffTop
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.finiteTop,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.finiteDol
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.sheafComparison,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.linearAdditive
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.scalar_action_inv] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FrechetHodge.harmonic_surjective
    [`ANNS.ChapterIII.FrechetHodge.dual_harmonic] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FrechetHodge.dual_harmonic
    [`ANNS.ChapterIII.FrechetHodge.cycle_box,`ANNS.ChapterIII.FrechetHodge.toCohomology] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FrechetHodge.decomposition
    [`ANNS.ChapterIII.FrechetHodge.split_closed,`ANNS.ChapterIII.FrechetHodge.closed_split] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FrechetHodge.coexact
    [`ANNS.ChapterIII.FrechetHodge.transpose,`ANNS.ChapterIII.FrechetHodge.projected_box_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.FrechetHodge.transpose
    [`ANNS.Frechet.transpose_range_eq_annihilator_of_open] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.box_regular
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.global_regular,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.box_dol] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.global_regular
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.local_regular,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.recover_cut,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.cut_partition,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.cut_sum] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.recover_cut
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.pairing_output] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.pairing_output
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.coefficient_output,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.pairing_columns] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.coefficient_output
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.solve_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.solve_eq
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.gram_unit] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.gram_unit
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.gram_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.local_regular
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.regular_probes,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.pairing_inject] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.regular_probes
    [`ANNS.EllipticLocal.regular_of_duality,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.solves,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.exists_pde] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.solves
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.intertwine] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.exists_pde
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.elliptic_system,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.effect_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.onGlobal_column] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.elliptic_system
    [`ANNS.EllipticLocal.realize_entries,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.head_scalar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.head_scalar
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.leading_scalar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.leading_scalar
    [`ANNS.ChapterIII.Bidegree.FiberHodge.laplace_symbol,`ANNS.ChapterIII.Bidegree.FiberHodge.real_symbol_positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.laplace_symbol
    [`ANNS.ChapterIII.Bidegree.FiberHodge.normal_adjoint_symbol,`ANNS.ChapterIII.Bidegree.FiberHodge.symbol_anticommute] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.hodge_symbol
    [`ANNS.ChapterIII.Bidegree.FiberHodge.hodge_eh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.pairing_columns
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.paired_lebesgue] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.laplace_metric_symbol
    [`ANNS.ChapterIII.Bidegree.FiberHodge.laplace_symbol,`ANNS.ChapterIII.Bidegree.FiberHodge.sharp_norm] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.sharp_spec
    [`ANNS.ChapterIII.Bidegree.FiberHodge.dualD_expand] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
