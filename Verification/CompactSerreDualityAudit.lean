import ANNS.ChapterIII.CompactSerreDuality
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.duality
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_ii
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_i
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.summed
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.duality_class
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.representatives
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.duality_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.splitTwisted
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.splitGroup
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.splitSheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.onClopen
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Group.productIso
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.Group.derived_additive
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.dualTwist
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.homIso
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.canonicalLine
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.sameTransition
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.jacobian
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_ii_rank
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.forRank
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.induced
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.induced_class
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.induced_metric
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.twistSheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.topComparison
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.topIso
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.dolIso
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.perfect
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingDol_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.beta_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.harmonic_test
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingDol
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_beta
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.beta_normalization
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.metricDual
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_dbar
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.wedge
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.integral_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.Hermitian.toBaseMetric
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.separate_left
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.onLocus
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.restricted_rank
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.disjoint
#print axioms ANNS.ChapterIII.ComplexGeometry.Serre.ranks_finite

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.duality
    [`ANNS.ChapterIII.ComplexGeometry.Serre.Group.upgrade,`ANNS.ChapterIII.ComplexGeometry.Serre.summed,`ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_i,`ANNS.ChapterIII.ComplexGeometry.Serre.finiteTwisted,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_ii
    [`ANNS.ChapterIII.ComplexGeometry.Serre.duality,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_i
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.finite_hausdorff,`ANNS.ChapterIII.ComplexGeometry.corollary_2_16,`ANNS.ChapterIII.ComplexGeometry.Serre.compact_countable,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.summed
    [`ANNS.ChapterIII.ComplexGeometry.Serre.localDuality,`ANNS.ChapterIII.ComplexGeometry.Serre.splitGroup,`ANNS.ChapterIII.ComplexGeometry.Serre.splitTwisted,`LinearMap.lsum,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.duality_class
    [`ANNS.ChapterIII.ComplexGeometry.Serre.duality_apply,`ANNS.ChapterIII.ComplexGeometry.Serre.integralOn_class,`ANNS.ChapterIII.ComplexGeometry.Serre.induced_class,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.representatives
    [`ANNS.ChapterIII.ComplexGeometry.Serre.left_onto,`ANNS.ChapterIII.ComplexGeometry.Serre.right_onto] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.duality_apply
    [`ANNS.ChapterIII.ComplexGeometry.Serre.summed,`LinearMap.sum_apply,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.splitTwisted
    [`ANNS.ChapterIII.ComplexGeometry.Serre.splitGroup,`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.dualTwist] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.splitGroup
    [`ANNS.ChapterIII.ComplexGeometry.Serre.splitSheaf,`ANNS.ChapterIII.ComplexGeometry.Serre.onClopen,`ANNS.ChapterIII.ComplexGeometry.Serre.Group.productIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.splitSheaf
    [`ANNS.ChapterII.Ringed.OpenRank.isoEquiv,`ANNS.ChapterII.Ringed.OpenRank.partIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.onClopen
    [`Oka.Grauert.FiniteComparison.linear,`Oka.Grauert.ClosedSupport.finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.linearComparison] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.Group.productIso
    [`ANNS.ChapterIII.ComplexGeometry.Serre.Group.biproductIso,`ANNS.ChapterIII.ComplexGeometry.Serre.Group.derived_additive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.Group.derived_additive
    [`CategoryTheory.InjectiveResolution.isoRightDerivedObj_hom_naturality] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.dualTwist
    [`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.homIso,`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.topForms,`ANNS.ChapterII.Ringed.InternalHom.proposition_3_108_tensor] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.homIso
    [`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.down_up,`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.up_down] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.canonicalLine
    [`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.sameTransition,`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.align] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.sameTransition
    [`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.jacobian,`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.sourceEntry,`ANNS.ChapterIII.ComplexGeometry.Tangent.canonical_cech] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.jacobian
    [`ANNS.ChapterIII.ComplexGeometry.Serre.OnOpen.near] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.lemma_2_121_ii_rank
    [`ANNS.ChapterIII.ComplexGeometry.Serre.forRank,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.forRank
    [`ANNS.ChapterIII.ComplexGeometry.Serre.induced,`ANNS.ChapterIII.ComplexGeometry.Tangent.Hermitian.choose,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Gluing.sectionIso,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.induced
    [`ANNS.ChapterIII.ComplexGeometry.Serre.twisted,`ANNS.ChapterIII.ComplexGeometry.Serre.ordinary,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.dolIso,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.induced_class
    [`ANNS.ChapterIII.ComplexGeometry.Serre.induced,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.induced_metric
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.dolIso_independent,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.twistSheaf
    [`ANNS.ChapterIII.ComplexGeometry.Serre.dualSheaf,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaTensor] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.topComparison
    [`ANNS.ChapterIII.ComplexGeometry.Serre.comparison,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.hausdorffTop,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.topIso
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.dolIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.finite_quotient,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.dolIso
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.perfect,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.perfect
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingDol_injective,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingDol_flip_injective,`LinearMap.IsPerfPair.of_injective,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingDol_injective
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.harmonicIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.beta_closed,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.harmonic_positive,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.beta_closed
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.separate,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.harmonic_test,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.stokes,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.harmonic_test
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.orthogonal_split,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_beta,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.pairingDol
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.vanish_left,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.vanish_right,`LinearMap.liftQ₂] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_beta
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.value_beta] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.beta_normalization
    [`ANNS.ChapterIII.Bidegree.FiberHodge.conjugate_star_product,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.beta_column,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pair_star_expansion] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.metricDual
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.dualValues_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.lower_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_dbar
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.stokes_part,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.density_dbar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.wedge
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.contract_change,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.dual_change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.integral_independent
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.integral_chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.Hermitian.toBaseMetric
    [`ANNS.ChapterIII.ComplexGeometry.Tangent.Hermitian.smooth_chart,`ANNS.ChapterIII.ComplexGeometry.Tangent.Hermitian.positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.separate_left
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.integrate_flip,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.positive_test] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.onLocus
    [`ANNS.ChapterIII.ComplexGeometry.Serre.forRank,`ANNS.ChapterIII.ComplexGeometry.Serre.restricted_rank,`ANNS.ChapterIII.ComplexGeometry.Serre.compact_locus,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.restricted_rank
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Varying.const_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.disjoint
    [`ANNS.ChapterII.Ringed.GeometricDescent.Locus.disjoint] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Serre.ranks_finite
    [`IsCompact.finite_of_discrete] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
