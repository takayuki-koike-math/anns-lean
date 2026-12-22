import ANNS.ChapterIII.LeviFlatExamples
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.constants_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.LeviLeaf.on_compact
#print axioms ANNS.ChapterIII.GrauertTorus.independent
#print axioms ANNS.ChapterIII.GrauertTorus.dense_leaf
#print axioms ANNS.ChapterIII.GrauertTorus.level_flat
#print axioms ANNS.ChapterIII.GrauertTorus.one_sided
#print axioms ANNS.ChapterIII.GrauertTorus.two_sided
#print axioms ANNS.ChapterIII.GrauertTorus.weak_not_convex
#print axioms ANNS.ChapterIII.GrauertTorus.weak
#print axioms ANNS.ChapterIII.GrauertTorus.section_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.lemma_2_197
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.by_character
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.character_formula
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.cohomology
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.trivial_of_section
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.unitary_of_structure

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LeviLeaf.constants_bijective
    [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.section_eq,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.unique_section,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.on_compact] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.LeviLeaf.on_compact
    [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.DenseLeaf.constant,`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.along_integral,`ANNS.ChapterIII.Cartan.Boundary.Concavity.peak] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.independent
    [`ANNS.ChapterIII.GrauertTorus.period_vector,`ANNS.ChapterIII.GrauertTorus.periods] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.dense_leaf
    [`ANNS.ChapterIII.GrauertTorus.dense,`ANNS.ChapterIII.GrauertTorus.integral] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.level_flat
    [`ANNS.ChapterIII.GrauertTorus.cut_flat] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.one_sided
    [`ANNS.ChapterIII.GrauertTorus.band_frontier,`ANNS.ChapterIII.GrauertTorus.boundary_chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.two_sided
    [`ANNS.ChapterIII.GrauertTorus.boundary_chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.weak_not_convex
    [`ANNS.ChapterIII.GrauertTorus.weak,`ANNS.ChapterIII.GrauertTorus.not_convex,`ANNS.ChapterIII.GrauertTorus.not_stein] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.weak
    [`ANNS.ChapterIII.GrauertTorus.compact_closure,`ANNS.ChapterIII.GrauertTorus.psh_rho,`ANNS.ChapterIII.GrauertTorus.smooth_rho] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.GrauertTorus.section_eq
    [`ANNS.ChapterIII.GrauertTorus.band_constant,`ANNS.ChapterIII.GrauertTorus.level_constant] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.lemma_2_197
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.flat_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.of_definition,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.unitary_of_structure] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.by_character
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_image_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.via_class] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.character_formula
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.by_character,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_unique] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.cohomology
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.in_degree_zero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.sections_dimension] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.trivial_of_section
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.no_zeros,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.trivialize] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.unitary_of_structure
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FlatLine.line_coefficient,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.Flat.value_unitary] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
