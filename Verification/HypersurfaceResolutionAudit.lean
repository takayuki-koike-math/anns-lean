import ANNS.ChapterIII.HypersurfaceResolution
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_input
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_with_gluing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.compact_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.refine_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.resolve_singular_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.resolve_singular_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_of_log
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_of_local_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_iff_tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principal_below_prime
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.exceptional_prime
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.across_exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.strict_at_maximum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_complex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_reduced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.strict_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.carrier_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.carrier_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.carrier_subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.line
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.strict_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.clear_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.order_two
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.compact_locus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.bound_carrier
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.smooth_carrier
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.smooth_carrier
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.double_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.smooth_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.log_of_hypersurface_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_near_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_model_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.of_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.isOpenMap
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.singular_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.manifold
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.local_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.cover_target
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.descend_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_inj
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synced.saturated
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synced.chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.eq_of_base
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Tracks.upstairs
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Tracks.blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.matched_above
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synced.blow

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_with_gluing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_input] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.compact_support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_with_gluing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.refine_singular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principalization_input] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.resolve_singular_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.refine_singular] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.resolve_singular_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.refine_singular] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_of_local_steps
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.resolve_singular_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_of_log] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_iff_tower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.refine_singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_of_log] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.across_exceptional
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.principal_below_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.exceptional_prime] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.strict_at_maximum
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.across_exceptional] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_range] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.strict_stage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_range,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.strict_at_maximum] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.carrier_iso
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.carrier_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_range,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_reduced] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.strict_steps
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.carrier_iso,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.strict_stage,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.line,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.carrier_subset] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.compact_locus
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_range] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.bound_carrier
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.compact_locus] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.smooth_carrier
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.clear_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.compact_locus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.strict_steps,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.order_two] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.smooth_carrier
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.bound_carrier,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.smooth_carrier] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.double_singular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.carrier_regular] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.smooth_steps
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.smooth_carrier,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.double_singular] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.log_of_hypersurface_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.smooth_steps,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.resolve_singular_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_near_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.log_of_hypersurface_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.finite_of_log] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_near_2_72] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_model_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.hypersurface_2_72] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.dense
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.isOpenMap] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.lift
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.local_iso
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.point
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.cover_target
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.point] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.descend_stage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.center,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.lift] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synced.chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.locus_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.eq_of_base
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.away_injective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Tracks.upstairs
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_inj,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.eq_of_base] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Tracks.blow
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Tracks.upstairs] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.matched_above
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.embed_inj,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.OpenSheets.Lift.unique] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synced.blow
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.matched_above] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
