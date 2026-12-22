import ANNS.ChapterIII.LocalResolutionFactors
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.Piece
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.total
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.projection
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.enter_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.enter_proj
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.enter_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.Covers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.complex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.reduced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.proper
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Desingularization
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.FiniteNear
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.OnOpens
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Covers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_resolved
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.identity
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Desingularization.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Desingularization.compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.on_square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Desingularization.on_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.across
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.bound_from
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.window
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_opens
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.OnOpens.near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.factored_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.near_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smoothing_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.enlarge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.enlarge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.enlarge
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.change_source
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.compose
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.compose
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.trans
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.finish
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.identity
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.range_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.injective_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.refl
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.region
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.trans
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.glue
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.onto
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.injective_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.away
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.modification
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.centers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.smoothing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.finite_smoothing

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_resolved
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_steps] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Desingularization.pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Desingularization.compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.compact] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Desingularization.on_open
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Smoothing.on_square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.bound_from
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.inside,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.across,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smooth_restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.bound_from] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_opens
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.OnOpens.near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.window] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.factored_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_opens,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.OnOpens.near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.near_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_opens,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.OnOpens.near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.smoothing_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_opens,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.factored_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.enlarge
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.enlarge] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.enlarge
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.enlarge] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.compose
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.change_source] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.compose
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Bound.compose] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.trans
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.enlarge,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.compose] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.finish
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.trans] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_steps] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.identity
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.finite] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.one
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.finite] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.range_map
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.inside] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.injective_off] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.trans
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.region] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.lift
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.unique,`ANNS.ChapterIII.ComplexGeometry.OpenLift.factor_comp] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.glue
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.proper,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.enter_proj,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.enter_range,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.compact] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.onto
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.range_map] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.injective_off
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.injective_off] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.dense
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.dense] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.away
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.injective_off,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.cover] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.modification
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.glue,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.onto,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.away] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Chart.Included.region] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.OnOpens.near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Factored.on_opens] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.centers
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.modification,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.of_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.cover] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.centers,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Restricts.smooth] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.finite_smoothing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.Compatible.smoothing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups.ModificationByCenters.finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LimitGluing.proper] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
