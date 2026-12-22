import ANNS.ChapterIII.LocalResolutionDifference
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.open_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.single
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_partition
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.compact_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.analytic_scattered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_scattered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.scattered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.thin
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_thin
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_scattered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.chart_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.inverse_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_double
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_connected
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_noncompact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.no_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_difference
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locally_finite_not_tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_across
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_across_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.sum_square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_iff_compact_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.noncompact_component
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.cancel_right
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.morphism
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.compare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.small_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.small_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.left
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.right
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.down
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.innerSquare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.outerSquare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.modification
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.outside_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.lift_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.lift_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.exists_patch
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.sequence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.extend_locally_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.resolve_neighbourhood
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.neighbourhood_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.disjoint_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.assemble
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_parts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.countable_charts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.clopen_charts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolated_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.refine
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.compact_charts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolated_finite_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolated_tower_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.shrink_hypersurface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.HypersurfaceAt
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.chart_single
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.Spot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.fill
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.nc_or_spot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.spot_of_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.curve_spot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.curve_or_crossing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.component_shrink
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.compact_trace
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.SmoothNear
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.smooth_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.smooth_trace
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.component_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_component_union
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_except_component
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverseMap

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.single
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.open_part] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.open_part] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.single,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smooth] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_partition
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.disjoint_open] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_partition,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_except_component] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.compact_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smoothing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_components] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_scattered
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_partition,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.analytic_scattered] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.scattered
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smoothing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_scattered] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.thin
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.scattered] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_thin
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_scattered
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.scattered,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_thin] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.inverse_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.chart_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_bijective
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_double
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.inverse_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_analytic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_bijective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.transverse_range] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_double,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.thin,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_thin] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.no_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.obstruction] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_difference
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_connected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_noncompact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_smoothing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.obstruction,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.entire_exists] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locally_finite_not_tower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_difference] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_across
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.exists_patch,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.sequence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_across_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_across] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.tower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.sum_square,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_across] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.factored_any_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_iff_compact_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.noncompact_component
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.tower_iff_compact_components] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.morphism
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.cancel_right] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.compare
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.morphism] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.small_stage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.small_over] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.lift_over
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.small_over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.innerSquare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.outerSquare] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.lift_stage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.small_stage,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.innerSquare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.outerSquare] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.sequence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.lift_stage,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.Patch.lift_over] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.extend_locally_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.exists_patch,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Extend.sequence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.resolve_neighbourhood
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.extend_locally_finite] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.neighbourhood_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.resolve_neighbourhood] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.assemble
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.neighbourhood_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_parts
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.disjoint_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.assemble] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.countable_charts
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_parts] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.clopen_charts
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.countable_charts] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolated_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolate,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_parts] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.compact_charts
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.clopen_charts,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.refine] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolated_finite_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.compact_charts] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolated_tower_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.isolated_finite_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.chart_single
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.shrink_hypersurface] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.fill
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.clopen_charts] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.nc_or_spot
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.fill] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.curve_spot
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.spot_of_chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.curve_or_crossing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.nc_or_spot,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.curve_spot] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.compact_trace
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.component_shrink] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.smooth_trace
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.compact_trace] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.component_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.smooth_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.compact_charts,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.smooth_trace] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_except_component
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.closed_component_union] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
