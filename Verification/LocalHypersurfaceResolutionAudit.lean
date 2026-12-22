import ANNS.ChapterIII.LocalHypersurfaceResolution
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.covered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.smaller
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.descend
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.bounded
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.resolves
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.compact_target
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.log
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.of_synced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.lift_generators
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.on_sheet
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.generators
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.positive
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.minimal_size
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.project
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.transfer
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.dimension_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.modeled
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.chart_germ_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.charts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.restrict_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.read_coordinate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.overlap
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.pair
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.singular_double
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.singular_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ambientPairs.relates
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_both
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.synced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.compact_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.presentation
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.finite_of_hypersurface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.join_charts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.join_open_charts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.sum_piecewise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.sum_resolution
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.locally_hypersurface_2_72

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.regular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.covered] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.stage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.covered] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.blow
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.stage] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.smaller
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.descend
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.smaller,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.blow] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.bounded
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.descend] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.resolves
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.smaller,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.bounded] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.log
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.compact_target,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.resolves] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.log] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.transfer
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.lift_generators,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.project,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.generators] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.dimension_le
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.transfer,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.minimal_size] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.modeled
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.dimension_le] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.charts
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.transfer,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.modeled,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.chart_germ_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.overlap
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.charts,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.restrict_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.read_coordinate] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.singular_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.singular_double] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_both
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.synced
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.singular_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.on_sheet,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.positive,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MinimalAmbient.MinimalAt.overlap,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_both,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ambientPairs.relates] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.presentation
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.compact_lift,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.of_synced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.synced] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.finite_of_hypersurface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.presentation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.finite] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.join_open_charts
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.join_charts] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.sum_piecewise
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.join_open_charts] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.sum_resolution
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_sum,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.sum_piecewise,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.finite_of_hypersurface] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.locally_hypersurface_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.sum_resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.synced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SheetCover.bounded] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
