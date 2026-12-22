import ANNS.ChapterIII.HodgeExamples
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.genus_betti
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_127
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.surface_betti_two
#print axioms ANNS.ChapterIII.ProjectiveTopology.hyperplane_epi
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.fs_kahler
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_128
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.projective_betti
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.projective_power
#print axioms ANNS.ChapterIII.ProjectiveTopology.Hopf.orbit_iff
#print axioms ANNS.ChapterIII.ProjectiveTopology.Hopf.proper_action
#print axioms ANNS.ChapterIII.ProjectiveTopology.Hopf.surface
#print axioms ANNS.ChapterIII.ProjectiveTopology.Hopf.diffeo
#print axioms ANNS.ChapterIII.ProjectiveTopology.Hopf.polarDiffeo
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.hopf_betti
#print axioms ANNS.ChapterIII.ProjectiveTopology.Hopf.hopf_surface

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.genus_betti
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.surfacePeriods,`ANNS.AlgebraicTopology.Cell.Surface.example_I_7_7] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_127
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.genus_betti,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.b_one,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.oneFormSections,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.surface_betti_two
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.number_top,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.number_reflection,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ProjectiveTopology.hyperplane_epi
    [`ANNS.ChapterIII.ProjectiveTopology.retract,`ANNS.ChapterIII.ProjectiveTopology.overlapSphere,`ANNS.ChapterIII.ProjectiveTopology.epi_of_cover,`ANNS.Spheres.off_degree] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.fs_kahler
    [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.isPositive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_128
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.projective_betti_le,`ANNS.ChapterIII.ProjectiveTopology.hyperplane_epi,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.diagonal_pos,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.projective_betti
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_128,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singular_hodge_sum,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.projective_power
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.singular_power_ne_zero,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ProjectiveTopology.Hopf.orbit_iff
    [`ANNS.ChapterIII.ProjectiveTopology.Hopf.translate,`ANNS.ChapterIII.ProjectiveTopology.Hopf.cover_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ProjectiveTopology.Hopf.proper_action
    [`ANNS.ChapterIII.ProjectiveTopology.Hopf.height_step] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ProjectiveTopology.Hopf.surface
    [`ANNS.ChapterIII.ProjectiveTopology.Hopf.transition,`ANNS.ChapterIII.ProjectiveTopology.Hopf.change_lift] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ProjectiveTopology.Hopf.diffeo
    [`ANNS.ChapterIII.ProjectiveTopology.Hopf.forward_smooth,`ANNS.ChapterIII.ProjectiveTopology.Hopf.inverse_smooth,`ANNS.ChapterIII.ProjectiveTopology.Hopf.turn_smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ProjectiveTopology.Hopf.polarDiffeo
    [`ANNS.ChapterIII.ProjectiveTopology.Hopf.polar_smooth,`ANNS.ChapterIII.ProjectiveTopology.Hopf.polar_inverse_smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.hopf_betti
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.periods,`ANNS.ChapterIII.ProjectiveTopology.Hopf.loops,`ANNS.ChapterIII.ProjectiveTopology.Hopf.sphere_character,`ANNS.ChapterIII.ProjectiveTopology.Hopf.character,`ANNS.AlgebraicTopology.windingIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ProjectiveTopology.Hopf.hopf_surface
    [`ANNS.ChapterIII.ProjectiveTopology.Hopf.surface,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.hopf_betti,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_129,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.odd_betti_even,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
