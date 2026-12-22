import ANNS.ChapterIII.SamuelPersistence
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.mark_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.all
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.checks
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.checks_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.start
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.required_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.singles
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.first
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.first
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.origin
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.base_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.recover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.improve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.start
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.dense_mix
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.insert
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.mixture
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.resolve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.split_all
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.marker
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.resolve_marker
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.clear_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.controlled_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.controlled_locus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.conditions
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.at_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.active
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.lower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.improves
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.near_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_through
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.uniform_tests
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_tests
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.grade_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.smaller_minor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.no_minor_choice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_small
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.rank_subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_rank
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_bounds
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.compact_bounds
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Window.enlarge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.AtLeast.equal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.choose_bounds
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.apply
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.high
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.next
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.StrictData.route_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.StrictData.route_blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.StrictData.route_id
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.along
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.lowering
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.first_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.from_profile
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.embedded
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.strong
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.finite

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.all
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.intrinsic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.checks
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.all] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minor_size,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minor_mem] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.checks_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.checks] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.start
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.checks] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.first
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.singles,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.required_pos] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.first
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.first] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.origin
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.base_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.checks_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.base_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.recover
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.recover] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.improve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.improve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.insert
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.dense_mix] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.mixture
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.start,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.insert] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.marker
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.mixture,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.mark_pos] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.resolve_marker
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.marker,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.resolve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.controlled_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.clear_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.controlled_locus
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.controlled_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.integral
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.split_all,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.controlled_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_at] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.conditions
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Mixture.split_all,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.controlled_locus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_at] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.at_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.conditions] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.active
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.at_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.origin] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.lower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.integral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.improves
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.integral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.improve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.at_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.near_components] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_through
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_pair] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.uniform_tests
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.stable_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_through] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_tests
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.uniform_tests] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_small
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.smaller_minor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.grade_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.no_minor_choice] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.rank_subset
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_small] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_rank
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.rank_subset] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_bounds
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_tests,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_rank] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.compact_bounds
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.uniform_tests,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.analytic_rank] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.choose_bounds
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.compact_bounds,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Window.enlarge,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.AtLeast.equal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.high
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.active,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.at_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.apply,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Checks.threshold] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.next
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.improves] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.along
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.next,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.StrictData.route_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.high,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.StrictData.route_blow] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.lowering
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.resolve_marker,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.StrictData.route_id,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Marker.along] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.step
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.first_zero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.choose_bounds,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.lowering] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.from_profile
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.step] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.embedded
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.from_profile] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.strong
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.embedded] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.PersistsHigh.strong] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
