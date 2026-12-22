import ANNS.ChapterIII.LocalResolutionSeries
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.of_tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.modification
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.first_not_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.ordered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.two_of_three
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.two
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.two
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.compact_preOpen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.active_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.complete
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_two
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.two_not_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.essential_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.remove_wall
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_locus_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.here_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_smooth_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.depth_smooth_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_at_depth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_at_depth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_anti
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_sub
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singularPart_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.series_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.series_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.modification
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.widen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.attach
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.append
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.after_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.index_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.complete
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ResolvedIn.smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ResolvedIn.complete
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.last
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.advance
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.open_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.of_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.drop
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.resolve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.resolve_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.compact_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.of_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.crossings_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.widenTower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.active
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.changes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.shiftStage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.activeStages
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ResolvedIn
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.finite_neighbourhood
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.resolve_compact_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.desingularize_compact_components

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.modification
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.modification] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.first_not_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix.attach] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.ordered
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.factorization,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.two_of_three
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.widenTower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.two
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.ordered,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.two_of_three] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.two
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.two,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.single,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.smooth] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.active_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.compact_preOpen] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.active_finite] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.complete
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.smoothing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.finite] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_two
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DoubleOutside.two,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_double,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.exceptional_scattered,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_scattered] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.two_not_one
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.surface_two,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.obstruction,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.entire_exists] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.essential_limit
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.two_not_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.TwoTowers.complete,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.first_not_finite] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_locus_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_subset,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.remove_wall] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.here_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_smooth_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_locus_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.depth_smooth_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.locus_smooth_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_at_depth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.depth_smooth_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_at_depth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_at_depth] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_anti
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_sub
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_anti] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_open
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singularPart_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_at_depth] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_on
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.series_one
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.series_zero] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.modification
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.modification] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.widen
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.widenTower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.attach
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Prefix.attach] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.after_stage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.widenTower,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.attach] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.compact_preOpen] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.complete
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.smoothing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ResolvedIn.smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.smoothing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ResolvedIn.complete
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.complete] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.last
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.widenTower,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.finish,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.advance
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Series.after_stage,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.prepare_all,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.zero
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.open_part] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.open_part,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_on] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.drop
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.of_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_on,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.resolve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.zero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.last,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.advance,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iterSing_sub,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.drop] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.resolve_singular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.resolve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.compact_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.resolve_singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.of_components] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.crossings_dimension
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.of_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.NCOff.compact_components] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.finite_neighbourhood
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart.finite_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.resolve_compact_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.finite_neighbourhood,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_input,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.component_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.desingularize_compact_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Neighbourhoods.resolve_compact_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_resolved] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
