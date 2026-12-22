import ANNS.ChapterIII.CompactKahlerDoubleLemma
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pure_closed_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mixed_split
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.killed_by_all
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.closed_anti_split
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_split
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.double_of_perp
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_125
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.edge_exact_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.exact_connection
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.real_function_potential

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.pure_closed_iff
    [`ANNS.ChapterIII.Bidegree.pick_other] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mixed_split
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.decompose,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.dagger_mixed,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.killed_by_all
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.total_kernel,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.flat_boxes] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.closed_anti_split
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.coexact_zero,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.mixed_split,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_split
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.unstar_closed,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.unstar_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.unstar_coexact,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.double_of_perp
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_split,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_primitive,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_holDag_swap,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_hol_swap,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_125
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.double_of_perp,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.perpendicular_of_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.double_implies,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.edge_exact_zero
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_125,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.exact_connection
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.flat_hol,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.exact_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.real_function_potential
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_125_real,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.represents_function,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.typed_potential,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.real_of_potential,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
