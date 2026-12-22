import ANNS.ChapterIII.FlatLineUniqueness
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.component_nhds
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.compact_peak
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.modulus_peak
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.inclusion
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.I_cech
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lift_coboundary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lemma_2_130
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheafI_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.unitary_scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.image_iff_flat
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.holomorphic_line_iff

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.component_nhds
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.finite_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.family_cover] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.compact_peak
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.component_open,`ANNS.ChapterIII.Plurisubharmonic.Space.PshOn.maximum] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.modulus_peak
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.log_sections_on,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.same_norm] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.inclusion
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.scalar_section,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.scalar_res] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.I_cech
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.inclusion,`ANNS.ChapterII.Ringed.Descent.remark_3_104] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lift_coboundary
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.unit_phase_local,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.gauge_relation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.normalized_value] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lemma_2_130
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lift_coboundary,`ANNS.ChapterII.OrderedCech.exercise_II_3_ii] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheafI_map
    [`ANNS.ChapterII.OrderedCech.Comparison.global_natural] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_injective
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lemma_2_130,`ANNS.ChapterII.OrderedCech.Comparison.global_degree_one_iso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.unitary_scalar
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Flat.germ_eq_constant,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Flat.line_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.image_iff_flat
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.flat_of_image,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.lift_frames,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.structureOfCircle] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_image_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_injective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.holomorphic_line_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_unique,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.picardIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
