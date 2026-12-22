import ANNS.ChapterIII.MonomialPrincipalization
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.pair_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Meet.symm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Refines.old
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Refines.exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Refines.separate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LeOn.refl
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LeOn.trans
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Cross.ne
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.ordered_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LeOn.raise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Ordered.raise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Cross.pos
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Cross.lower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Bounds.keep
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Bounds.peaks_ssubset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Bounds.drop
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.bounded_plan
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.pair_plan
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Hit.common
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Pivot.raise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Compared.raise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LeOn.of_active
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Pivot.choose_min
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Pivot.principal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Cross.active_pos
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.active_raise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Sorted.raise
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.hit_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.two
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.PairPlan.sort
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.sortable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Compared.plan
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.PairPlan.check
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.checkable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Pivot.plan
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.mixed_two
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.mixed_ssubset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.mixed_drop
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.pivot_of_empty
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.plan_by_count
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_plan
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.possible_refines
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Refines.subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Plan.schedule
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Schedule.subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_schedule
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.shift_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.unshift_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.shift_unshift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.unshift_shift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.chartMap_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.chartMap_base
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.chartMap_factor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.chartMap_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.reframe
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.reindex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.mem_stratum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Axes.on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Axes.off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.space
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.axes_of_local
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.end_block
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.separate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.first_block
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Axes.permute
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Aligned.on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Aligned.off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Aligned.chosen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Aligned.free
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Aligned.tied
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Axes.align
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.align
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.intersection
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.smooth_from_form
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.move_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.closed_plane
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.dense_plane_compl
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.plane_closure
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.pure_union
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.select_insert
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.hypersurface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.in_label
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.normalAt
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.plane_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.of_axes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.criterion
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinate_boundary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.overlap_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.putLast_last
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.putLast_ratios
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.order_left
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.order_right
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.order_lead
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.order_ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.point_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.ratioMap_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.ratio_cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.read_blocks
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.read_ordered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.panel
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.panel_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.pre_strict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.strict_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.inverse
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.up_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.old
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.old_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.pivot_slot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.missing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.missing_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.missing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.refines
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.unique_label
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.axes_updated
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.axes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.away_axes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.up
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.relabel
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.strict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.strict_selected
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.disjoint
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.strict_simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.unchanged
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.chosen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.next
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.radical_axis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.plane_ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.pull_axis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.pull_fixed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.pull_lead
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.pull_ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.total
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.total_axis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.factor_exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.factor_old
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.factor_absent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.factor_fixed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.factor_tied
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.descend_product
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.transverse
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.containing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.away_ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.unit_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_tied
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_free
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.raised_prod
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_term
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.up
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.term_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.term_top
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.contains
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.term_principal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.anti
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.least
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.principal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.dense_union
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.support_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.finish
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.after_step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Schedule.execute
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.faces_inverse
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.term_inverse
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.resolve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.uniform
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.monomial_2_71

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.bounded_plan
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Bounds.drop,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Bounds.keep,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.ordered_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.plan_by_count
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.mixed_drop,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.mixed_two,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Pivot.plan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_schedule
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Plan.schedule,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_plan] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.simple
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.hypersurface,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.normalAt,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.in_label] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.axes
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.axes_updated,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.old_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.up
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.align,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.panel_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.axes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.away_axes] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.next
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.blow,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.up,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.refines] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_tied
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Panel.containing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.away_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_term
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.raised_prod,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_tied,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_free] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.up
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_term] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.finish
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.principal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.support_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.simple] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Schedule.execute
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.finish,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.next,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.up,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.contains,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.after_step] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.resolve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_schedule,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Schedule.execute] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.uniform
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_schedule,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Schedule.execute,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.restrict,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.monomial_2_71
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.uniform,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Schedule.execute,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_schedule] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
