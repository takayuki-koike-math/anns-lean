import ANNS.ChapterIII.DolbeaultComparison
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.theorem_2_116
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.dolbeaultIso
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.dolbeaultIsoC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentIso
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentIsoC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.formsToSheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.formsToSheafC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentsToSheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentsToSheafC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVector
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVectorC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.sheafIso
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.encode_natural
#print axioms ANNS.ChapterIII.VectorResolution.read_range
#print axioms ANNS.ChapterIII.VectorResolution.ordinaryIso
#print axioms ANNS.ChapterIII.VectorResolution.supportIso
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinaryA
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinaryK
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.supportA
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.supportK
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinary_commutes
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.support_commutes
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.current_class
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.current_classC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_forms
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_currents
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_square
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.degree_zero_discard
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.closedC_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.asTest
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.tests_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.compactA_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.compactK_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.topo_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.topoC_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.algebraic_forget
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compactForm
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compareCovers
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compareLF
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.discardCL
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.hausdorff_succ
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.hausdorff_succC
#print axioms ANNS.ChapterIII.DolbeaultQuotient.t2_succ
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.finite_hausdorff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.lf_complete
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.lf_bounded
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.changeLF
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.differentialC
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.diff_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.diff_point
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.changeCover
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.frechet
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.range_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.range_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.frameCoeffs
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.fixed_frechet
#print axioms ANNS.ChapterIII.DolbeaultQuotient.mapCL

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.theorem_2_116
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinary_triangle,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.support_triangle,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.inclusion_eq,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.inclusionC_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.dolbeaultIso
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.formsToSheaf,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaEncoding] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.dolbeaultIsoC
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.formsToSheafC,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaEncoding] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentIso
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentsToSheaf] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentIsoC
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentsToSheafC] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.formsToSheaf
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinaryA,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVector] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.formsToSheafC
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.supportA,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVectorC] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentsToSheaf
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinaryK,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVector] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.currentsToSheafC
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.supportK,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVectorC] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVector
    [`ANNS.ChapterIII.VectorResolution.ordinaryIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.sheafIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toVectorC
    [`ANNS.ChapterIII.VectorResolution.supportIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.sheafIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.sheafIso
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.encode_natural] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.encode_natural
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.read_encode,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Encoding.natural] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.VectorResolution.read_range
    [`ANNS.ChapterII.LocalDeRham.Diagram.value_range] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.VectorResolution.ordinaryIso
    [`ANNS.ChapterII.LocalDeRham.Vector.ordinary] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.VectorResolution.supportIso
    [`ANNS.ChapterII.LocalDeRham.Vector.compact] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinaryA
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionA,`ANNS.ChapterII.LocalDeRham.Diagram.ordinary] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinaryK
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionK,`ANNS.ChapterII.LocalDeRham.Diagram.ordinary] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.supportA
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionA,`ANNS.ChapterII.LocalDeRham.Diagram.compactlySupported] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.supportK
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionK,`ANNS.ChapterII.LocalDeRham.Diagram.compactlySupported] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ordinary_commutes
    [`ANNS.ChapterII.LocalDeRham.Diagram.Morphism.ordinary_induced] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.support_commutes
    [`ANNS.ChapterII.LocalDeRham.Diagram.Morphism.compact_induced] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.current_class
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.inclusion_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.current_classC
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.inclusionC_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_forms
    [`ANNS.ChapterIII.VectorResolution.change_apply,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_resolution] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_currents
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_forms,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_square] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.discard_square
    [`ANNS.ChapterII.LocalDeRham.Diagram.Morphism.forget_natural] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.degree_zero_discard
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.omegaZeroC,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.omegaZero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.closedC_bijective
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toForm_compact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Encoding.image] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.asTest
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.tests_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.tests_iff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.restrict_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.compactA_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.compactA_iff
    [`ANNS.ChapterII.LocalDeRham.Weights.compact_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.compactK_iff
    [`ANNS.ChapterII.LocalDeRham.Weights.compact_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.topo_eq
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compareCovers,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.cover_class] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.topoC_eq
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compareLF,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.lf_class] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.algebraic_forget
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.algebraicC,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.discardCL] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compactForm
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.compactA_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compareCovers
    [`ANNS.ChapterIII.DolbeaultQuotient.transportCL,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.changeCover] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compareLF
    [`ANNS.ChapterIII.DolbeaultQuotient.transportCL,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.changeLF] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.discardCL
    [`ANNS.ChapterIII.DolbeaultQuotient.mapCL] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.hausdorff_succ
    [`ANNS.ChapterIII.DolbeaultQuotient.t2_succ] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.hausdorff_succC
    [`ANNS.ChapterIII.DolbeaultQuotient.t2_succ] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.DolbeaultQuotient.t2_succ
    [`ANNS.ChapterI.lemma_6_2_iii,`ANNS.TopologicalCohomology.range_closed_of_hausdorff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.finite_hausdorff
    [`ANNS.TopologicalCohomology.finite_cohomology_t2] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.lf_complete
    [`ANNS.StrictLF.completeSpace,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.final,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.step_complete] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.lf_bounded
    [`ANNS.StrictLF.bounded_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.final] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.changeLF
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.changeLFMap,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compactMap] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.differentialC
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.compactMap,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.differential] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.diff_continuous
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.continuous_of_points,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.smoothRead_continuous,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.diff_point] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.diff_point
    [`ANNS.ChapterIII.Bidegree.FiberHodge.apply_derived,`ANNS.ChapterIII.Holomorphic.dbar_apply] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.changeCover
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.continuous_of_points,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.point_continuous] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.frechet
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.range_closed,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.jet_topology] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.range_closed
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.range_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.point_any] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.range_iff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.glue,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.record_point] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.frameCoeffs
    [`ANNS.ChapterIII.Bidegree.formula_93,`ANNS.ChapterIII.Bidegree.read_write] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.fixed_frechet
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.fixed_closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.DolbeaultQuotient.mapCL
    [`ANNS.ChapterIII.DolbeaultQuotient.quotient_map] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
