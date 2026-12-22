import ANNS.ChapterIII.InducedRestriction
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.volumeTerm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.volumeTerm_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.volumeTerm_nonneg
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.volumeTerm_integrable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.Inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.Inside.maps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.L1
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.Admissible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.mass
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.smooth_mass
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.coefficients
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.majorant
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.absolute
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.summable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.functional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.functional_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.isCurrent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.bidim
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.weighted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.weighted_action
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.weighted_type
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.weighted_real
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.multiply_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.smooth_wedge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.pluri_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_type
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_real
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_apply
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.weighted_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.smooth_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.smooth_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.weighted_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.transferred
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.change_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.shift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.independent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.trim_sums
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.trim
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.trim_admissible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.trim_mass
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.trim_inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.trim_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.trim_weighted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.Realizes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.Realizes.functional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.Realizes.stokes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWeighted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWeighted.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.change
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.independent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.positive
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.smooth_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.Realizes.trim
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWeighted.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.Realizes.mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWeighted.mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.Realizes.transport
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWeighted.change_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.change_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.glued
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.overlap
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.global_compatibility
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.WedgePatch
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.CompatiblePatches
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.WedgePatch.compatible
#print axioms ANNS.ChapterIII.RegularIntegration.Param.overWindow
#print axioms ANNS.ChapterIII.RegularIntegration.Param.over_closed
#print axioms ANNS.ChapterIII.RegularIntegration.Param.over_source
#print axioms ANNS.ChapterIII.RegularIntegration.Param.patch
#print axioms ANNS.ChapterIII.RegularIntegration.Param.boxOver
#print axioms ANNS.ChapterIII.RegularIntegration.Param.box_compact
#print axioms ANNS.ChapterIII.RegularIntegration.Param.box_patch
#print axioms ANNS.ChapterIII.RegularIntegration.Param.box_maps
#print axioms ANNS.ChapterIII.RegularIntegration.Param.plane
#print axioms ANNS.ChapterIII.RegularIntegration.Param.plane_continuous
#print axioms ANNS.ChapterIII.RegularIntegration.Param.piece
#print axioms ANNS.ChapterIII.RegularIntegration.Param.extension_supported
#print axioms ANNS.ChapterIII.RegularIntegration.Param.extension_density
#print axioms ANNS.ChapterIII.RegularIntegration.Param.piece_formula
#print axioms ANNS.ChapterIII.RegularIntegration.Param.part
#print axioms ANNS.ChapterIII.RegularIntegration.Param.part_maps
#print axioms ANNS.ChapterIII.RegularIntegration.Param.trace_le
#print axioms ANNS.ChapterIII.RegularIntegration.Param.finite_volume
#print axioms ANNS.ChapterIII.RegularIntegration.Param.series
#print axioms ANNS.ChapterIII.RegularIntegration.Param.series_inside
#print axioms ANNS.ChapterIII.RegularIntegration.Param.series_integral
#print axioms ANNS.ChapterIII.RegularIntegration.Param.InducedL1
#print axioms ANNS.ChapterIII.RegularIntegration.Param.InducedL1.mono
#print axioms ANNS.ChapterIII.RegularIntegration.Param.inducedL1_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IntegrableAlong
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IntegrableAlong.mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.realize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.restriction_in_window
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.singular_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IntegrableAlong.change
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.AlongAt
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.AlongAt.representative
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.AdmissibleAlong
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.admissibleAlong_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.AlongAt.patch
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.restriction_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.difference
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.decay
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.L1_convergence
#print axioms ANNS.ChapterIII.RegularIntegration.Param.InducedL1.convergence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.series
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.series_inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.series_mass
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.series_admissible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.series_functional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.series_weighted
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart
#print axioms ANNS.ChapterIII.RegularIntegration.Param.parameterDomain
#print axioms ANNS.ChapterIII.RegularIntegration.Param.parameter_sub
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart.compact
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart.mono
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart.upstairs
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart.parameter_compact_set
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart.proper
#print axioms ANNS.ChapterIII.RegularIntegration.Param.Immersed
#print axioms ANNS.ChapterIII.RegularIntegration.Param.immersed_regular
#print axioms ANNS.ChapterIII.RegularIntegration.Param.lift_function
#print axioms ANNS.ChapterIII.RegularIntegration.Param.lift_coordinates
#print axioms ANNS.ChapterIII.RegularIntegration.Param.gram_regular
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart.value
#print axioms ANNS.ChapterIII.RegularIntegration.Param.SheetChart.realizes
#print axioms ANNS.ChapterIII.RegularIntegration.Param.chart_at
#print axioms ANNS.ChapterIII.RegularIntegration.Param.on_sheet_potential
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWeighted.unique_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.unique_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.of_finite_weighted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.of_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.agree_finite
#print axioms ANNS.ChapterIII.RegularIntegration.Param.InducedL1.regular_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.on_sheet
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.usual
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.RegularAt
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.regular_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.WedgePatch.HasMass
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.WedgePatch.Agrees
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.WedgePatch.agrees
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.AlongAt.integrablePatch
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.restriction_2_100_full
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.Restricts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.remark_2_100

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.smooth_limit
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.smooth_limit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_limit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.smooth_wedge] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AdmissibleAlong,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_2_100]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.singular_2_100
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.restriction_in_window,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.realize,`ANNS.ChapterIII.RegularIntegration.Param.series_integral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_positive] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AdmissibleAlong,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_2_100]
  checkReferences `ANNS.ChapterIII.RegularIntegration.Param.InducedL1.convergence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.L1_convergence,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Piece.decay,`ANNS.ChapterIII.RegularIntegration.Param.finite_volume] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AdmissibleAlong,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_2_100]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.agree_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.of_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.IsWedge.unique_on,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Family.series_weighted] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AdmissibleAlong,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_2_100]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.remark_2_100
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_direct,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.restriction_2_100_full,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.regular_2_100,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Direct.global_compatibility,`ANNS.ChapterIII.RegularIntegration.Param.series_integral,`ANNS.ChapterIII.RegularIntegration.Param.finite_volume,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.weighted_limit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.Series.wedge_positive,`ANNS.ChapterIII.RegularIntegration.Param.SheetChart.realizes,`ANNS.ChapterIII.RegularIntegration.Param.gram_regular] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.AdmissibleAlong,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.regular_2_100]
