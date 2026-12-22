import ANNS.ChapterIII.SiuPotentialComparison
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.read_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.unique_potential
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.maximal_coefficient
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_of_analyticity
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.with_given_terms
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.smooth_primes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_curve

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.realizes_pieces,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.Piece.compat,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.extend_transport,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.horizontal_test,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.exists_piece,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.read_components,`ANNS.ChapterIII.LocalDolbeault.Regularization.lemma_2_118_psh,`ANNS.ChapterIII.Bidegree.Frame.form_d,`ANNS.ChapterIII.ChartTest.testD_extend] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.read_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.read_type,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.read_stokes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.read_positive,`ANNS.ChapterIII.Bidegree.Frame.Localization.components,`ANNS.ChapterIII.Bidegree.Frame.Localization.real_of_positive,`ANNS.ChapterIII.Bidegree.Frame.Localization.automatic,`ANNS.ChapterIII.Bidegree.Frame.Localization.no_silent_rows,`ANNS.ChapterIII.Bidegree.Frame.closed_reconstruct,`ANNS.ChapterIII.Bidegree.Frame.reconstruct_type,`ANNS.ChapterIII.Plurisubharmonic.Representation.positive_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.unique_potential
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Represents.unique] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.maximal_coefficient
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.removal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.prime_bound] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_of_analyticity
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.construct,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.with_given_terms
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.with_terms,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.smooth_primes
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.of_smooth_primes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.AnalyticInput] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Localized.local_potentials,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.curve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.curve_levels,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.curve_family,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.zero_source,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
