import ANNS.ChapterIII.SerreWithSupports
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.theorem_2_132_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.ordinaryCurrent_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.supportedCurrent_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.theorem_2_132_of_comparison
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.continuous_iotaC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iota_factor
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iotaC_factor
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iota_top
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingSupport
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integralLF_continuous
#print axioms ANNS.ChapterIII.DolbeaultQuotient.duality_surjective
#print axioms ANNS.ChapterIII.DolbeaultQuotient.transpose_iff_next
#print axioms ANNS.ChapterIII.DolbeaultQuotient.primal_iff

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.theorem_2_132_compact
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iotaCompact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iotaCCompact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.compact_annihilators,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.finite_quotient,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.ordinaryCurrent_bijective
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iotaC_factor,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iotaCCompact,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.supportedCurrent_bijective
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iota_factor,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iotaCompact,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.theorem_2_132_of_comparison
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iota_iff_next,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.hausdorff_shift,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.test_transpose_iff,`ANNS.ChapterIII.DolbeaultQuotient.tvs_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.continuous_iotaC
    [`ANNS.FullTestDuality.strong_of_separate,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.onTop_right,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.uniform_bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iota_factor
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.supportedCurrent_incl,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.inclusionC_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iotaC_factor
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.ordinaryCurrent_incl,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.inclusion_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iota_top
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.iota_iff_next,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dol_excess] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingSupport
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.supports_dbar,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_dbar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integralLF_continuous
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_flip,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.lf_continuous_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.uniform_bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.DolbeaultQuotient.duality_surjective
    [`StrongDual.exists_extension] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.DolbeaultQuotient.transpose_iff_next
    [`ANNS.Frechet.closed_range_iff_closed_transpose,`ANNS.DualPair.closure_transpose_range] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.DolbeaultQuotient.primal_iff
    [`ANNS.DualPair.separating_submodule,`ANNS.DualPair.exists_dual_eq_one] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
