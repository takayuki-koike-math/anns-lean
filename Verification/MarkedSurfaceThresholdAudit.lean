import ANNS.ChapterIII.MarkedSurfaceThreshold
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.open_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.clopen_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.analytic_clopen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.smooth_clopen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.boundary_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.closed_remainder
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_boundary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Clears.boundary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsBoundary.start
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsBoundary.step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_more
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.clear_more
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.zero_interior
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.zero_boundary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.dimension_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.dimension_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.interior_of_bot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.interior_iff_bot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.boundary_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.BoundaryBound.zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.dense_boundary_compl
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.cartier_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AlongCenter.id_total
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AlongCenter.id_add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AlongCenter.open_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.BoundaryBound.lower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.BoundaryBound.solve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsBoundary.clears
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_clears
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SimpleEquation.dim_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.curve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.low_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.local_surface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsBoundary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.BoundaryBound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.stage_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.proper
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.projected_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Clears.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Clears.near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Clears.on_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.next
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.points
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.succ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.increase
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.locus_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.full_square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.of_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.near_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.near_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.FullCentres.follow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.FullCentres.comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.full_blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.localDim
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.full_id
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.clears
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.realize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.FullCentres.congr
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.congr
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.FullCentres.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.on_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.FullCentres
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.smooth_trace
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.smooth_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.induced_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.induced_full
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.dense_locus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.dense_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.preimage_square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.full_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.bound_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_blow_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AlongCenter.order_add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.curve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_uniform
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inclusion_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.outside_open_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.dense_restriction
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.thin_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.contact_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ContactChart.surface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.surface_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_full
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.lower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Eligible.nonempty
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.small_subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.exists_eligible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Eligible.priority_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Eligible.erase
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Eligible.priority_erase
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.weights
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.replace_inj
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.replace_old
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.replace_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.replace_strict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.replace_weak
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Eligible.before
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.after
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.topFaces_after
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.drop
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.below_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.bounded_schedule
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.schedule
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.order_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.order_branch
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.order_product
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.active_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.order_term
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.stalk
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.single_order
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.test
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.high
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.along
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.empty
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.divide_prod
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.transform
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.restricted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.invertible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.id
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.pull_single
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.stratum_step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.clears
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.start
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.prepend
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.congr
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Schedule.execute
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.resolve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.resolve_uniform
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.resolve_presented
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.on_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Schedule
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Eligible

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.smooth_clopen
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.analytic_clopen] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.smooth_clopen,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.closed_remainder] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_boundary
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.open_part,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_components] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_more
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_boundary] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.BoundaryBound.solve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.boundary_analytic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.dense_boundary_compl,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.BoundaryBound.lower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.boundary_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.BoundaryBound.solve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_stage] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_clears
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsBoundary.clears] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SimpleEquation.dim_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.clear_more] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.low_dimension
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.curve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.local_surface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.low_dimension] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Clears.on_open
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Clears.near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Clears.restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.of_open
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.full_square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.increase,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.points] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.realize
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.step,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.next] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.on_open
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.proper,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.projected_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.induced_full
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.smooth_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.induced_at] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.full_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.induced_full,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.dense_locus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.preimage_square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_blow_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AlongCenter.order_add] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.thin_on
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.dense_restriction] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.thin_on,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.outside_open_part] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.contact_chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.start,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ContactChart.surface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.bound_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.curve_uniform,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CoefficientTransform.full_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.surface_point
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.contact_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ContactChart.surface,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.near_open] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.surface_point,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.near_off] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_full
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FullBound.realize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_smooth] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.MaximalOrder.surface_full,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.on_open] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.ClearsFull.lower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.FullCentres.follow] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.drop
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.topFaces_after] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.bounded_schedule
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.drop,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.weights,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Bounded.after] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.schedule
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.bounded_schedule] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.order_term
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.order_product] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.single_order
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.order_term] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.transform
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.divide_prod] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.stratum_step
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.pull_single] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Schedule.execute
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.stratum_step,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.transform,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.step] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.resolve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.schedule,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Schedule.execute] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.resolve_uniform
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.schedule,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Schedule.execute] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.resolve_presented
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.resolve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.ClearsWith.on_open
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.proper,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.restrict,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Threshold.Preserves.restrict,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.projected_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
