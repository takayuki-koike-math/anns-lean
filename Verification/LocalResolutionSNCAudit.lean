import ANNS.ChapterIII.LocalResolutionSNC
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.desingularization
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.formula
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.resolve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.from_log
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.on_square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.invertible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.log
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.log_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_blowup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.image_ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.induced_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.lift_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_all
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_of_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_of_smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.dense_inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_any
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_prescribed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.extend
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.extend
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_local
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.near_any
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.factored_any_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.across_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.open_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.cover_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.squares
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SmoothOutside.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.pull_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SmoothOutside.transform
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.strict_smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.prepare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.finish
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.prepare_all
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.complete
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.after
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.factorization
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.regular_link
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.compact_regular_core
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_window
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_for_image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.trace_component_window
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_germ_window
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.simple_of_compact_windows
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.includeMap
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SmoothOutside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.simple
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.simple_of_compact_windows] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.desingularization
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.simple,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.smoothing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.on_square
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.log
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.invertible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.simple,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.centers] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.log_singular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.from_log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.LogModification.resolve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_center
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_image] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_blowup
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.induced_stage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.includeMap,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.iso_blowup] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.lift_steps
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_center,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.induced_stage] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_range
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_center,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_all] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_of_steps
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.lift_steps,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_range,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_range,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.image_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_of_smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_of_steps] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.singular_inside,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_of_smoothing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.dense_inside] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_prescribed
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_any] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.extend
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_prescribed] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.extend
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.extend] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_local
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.extend] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.near_any
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.extend] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.factored_any_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.near_any,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_opens] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.across_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.extend] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.squares
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.extend_local,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.cover_map,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SmoothOutside.transform
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SmoothOutside.pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_off] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.strict_smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.pull_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.squares,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SmoothOutside.transform] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.squares] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.prepare
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.strict_smoothing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.finish
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.DisjointPatches.smoothing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.prepare_all
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.prepare] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.complete
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.finish] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.after
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.strict_off] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.step
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.after] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.factorization
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.prepare_all,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.step,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Split.complete] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.SingleOff.factorization] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.compact_regular_core
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.regular_link] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_window
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.compact_regular_core] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.trace_component_window
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_window,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_for_image] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_germ_window
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.trace_component_window] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.simple_of_compact_windows
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary.component_germ_window] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
