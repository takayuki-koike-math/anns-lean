import ANNS.ChapterIII.PullbackByPotentials
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.remark_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.global_eq_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Data.glued
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.change_current
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.compose_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.restriction
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.centers_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Pull.comp
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.admissible_iff
#print axioms ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_eq
#print axioms ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.pull_iff
#print axioms ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Pull.positive
#print axioms ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Pull.comp
#print axioms ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.change_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.singular_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.resolution_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.integrableAlong_iff_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AlongAt.representative
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.integrableAlong_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IntegrableAlong.L1_convergence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.smooth_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.positive
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.overlap
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWeighted.change_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.global_compatibility
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.on_sheet
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.SingleChart.realizes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.family_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.stokes
#print axioms ANNS.ChapterIII.Bidegree.Frame.J_gram
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.integrable_coeff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.smooth_wedge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.wedge_real
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.crossing_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.no_mass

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.remark_2_100
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Pull.admissible,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Pull.unique,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.compose,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.SameAt.comp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.global_eq_iff
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.currents_iff,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_eq,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.glue] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Data.glued
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.overlap,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.restrict_current,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.change_current
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.change_chart,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.pull_regular,`ANNS.ChapterIII.Bidegree.formula_125_currents] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.compose_chart
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.pull_coords,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Admissible.valid] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.restriction
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.remark_2_100] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.centers_iff
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.comp_psh,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.valid_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Pull.comp
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.composition_iff,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Pull.eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.admissible_iff
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Admissible.transfer,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.SameAt.finite_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_eq
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.shift_iff,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.difference,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.hessian_eq_iff,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.opposite,`ANNS.ChapterIII.Plurisubharmonic.Representation.weak_iff,`ANNS.ChapterIII.Plurisubharmonic.Mollifier.lemma_2_84] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.pull_iff
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.independent,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Potential.pull] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Pull.positive
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Potential.positive,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_closed,`ANNS.ChapterIII.Plurisubharmonic.Representation.RepOn.current] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.Pull.comp
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.independent] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.change_chart
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.pull_regular,`ANNS.ChapterIII.Bidegree.formula_125_currents,`ANNS.ChapterIII.Jacobian.formula_124] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AlongAt.patch,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.WedgePatch.compatible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.admissibleAlong_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.singular_2_100
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_in_window,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.local_descent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.weighted_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.resolution_independent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.mass_transfer,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.swap_mass,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.ae_swap,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.swap_gram,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.in_box] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.integrableAlong_iff_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.integrableAlong_potential_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.gram_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.lift_coordinates,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.sharp_regular,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.admissible_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AlongAt.representative
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.mass_transfer,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.integrableAlong_iff,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.change_current,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IntegrableAlong.change_chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.integrableAlong_iff
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IntegrableAlong.shift,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Overlap.plane_change,`ANNS.ChapterIII.Bidegree.Frame.sample_gram] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IntegrableAlong.L1_convergence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.L1_convergence,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_box] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.smooth_limit
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.smooth_limit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.integral_tendsto,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.smooth_wedge,`ANNS.ChapterIII.Bidegree.Frame.by_parts] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.positive
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.wedge_positive,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.measure_test,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.positive_test,`ANNS.ChapterIII.Bidegree.Frame.test_nonneg,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.wedge_closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.overlap
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.glued,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.change_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.restrict,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.restrict_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.descent_near_compact] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWeighted.change_chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Realizes.transport,`ANNS.ChapterIII.Bidegree.Frame.extend_change,`ANNS.ChapterIII.Bidegree.Frame.form_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.weighted_limit] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.global_compatibility
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.overlap,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.change_current,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.mono] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_2_100
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.usual,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.single_chart_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IntegrableAlong.pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.on_sheet] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.on_sheet
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.SingleChart.realizes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.IsWedge.unique_on,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.compact_wedge,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.restriction_action] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.SingleChart.realizes
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.single_chart_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.extension_density,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.ProperParam.compact_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.paired_lebesgue] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.family_integral
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.extension_sum,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.piece_formula,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.density_complex] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.stokes
    [`ANNS.ChapterIII.ChartTest.testD_extend,`ANNS.ChapterIII.Bidegree.Frame.form_d,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.Frame.J_gram
    [`ANNS.ChapterIII.Bidegree.Frame.cauchy_binet] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.integrable_coeff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.ratio_bound,`ANNS.ChapterIII.Bidegree.Frame.sample_bound,`ANNS.ChapterIII.Bidegree.Frame.bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.smooth_wedge
    [`ANNS.ChapterIII.Bidegree.Frame.dd_apply,`ANNS.ChapterIII.Bidegree.Frame.by_parts,`ANNS.ChapterIII.Bidegree.Frame.separate] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.wedge_real
    [`ANNS.ChapterIII.Bidegree.Frame.dd_real,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.weighted_real] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.crossing_2_100
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.connected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.no_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.potential,`ANNS.ChapterIII.Plurisubharmonic.Poles.log_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.no_mass
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Axes.log_other,`ANNS.ChapterIII.Bidegree.Frame.gram_positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
