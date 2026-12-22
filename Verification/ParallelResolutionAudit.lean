import ANNS.ChapterIII.ParallelResolution
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.cut_cylinder
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.axis_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.axis_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.axis_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.nc_domain
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.LocalPresentation.image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.presentation_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.nc_manifold
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.bad_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.LocalPresentation.preimage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.open_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.on_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.on_good
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.LocalPresentation.upper
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.bound_on_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.in_good
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.resolve_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.resolve_near_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.compact_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.leg_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.descend_leg
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.sum_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.leg_down
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.open_enter
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.covered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.enter_projection
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.project
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.enter_join
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.desc
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.enter_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.map_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.map_id
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.map_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.assignment
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.index_enter
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.mem_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.index_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.square
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.constant_index
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.clopen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_indices
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.hausdorff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.countable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.complex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.reduced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.manifold
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_of_slices
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.set_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.reassemble
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.pull_assemble
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.dense_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.analytic_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.in_summand
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.component
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.simple_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.onto
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.proper
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.injective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.open_of_enter
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.open_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.range_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.away
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.unit_blowup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.empty_stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.invertible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.map_invertible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.local_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.blowup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.stage_assemble
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.centre
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.level_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.edge_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.backward
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.tail_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.uniform
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.levels
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.projection_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.projection_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.projection_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.partition
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.enter_base
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.base_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.square_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.projection_slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.base_slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.simple_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.tower_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Resolvable.complete
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Resolved.witness
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Resolved.input
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.of_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.resolve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.resolve_fibres
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Resolvable.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Resolved.pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.resolve_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.locally_constant
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.dimension_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.dimension_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.finite_part
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.normal_crossing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.singular_crossing
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.hypersurface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.embedded_nc
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.embedded
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.remark_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.local_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.model_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.unlabelled_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.near_set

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.presentation_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.nc_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.resolve_near_compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.resolve_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.resolve_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_dimension
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_indices,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_slice,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_of_slices] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.simple_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.simple] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.proper
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_slice,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.compact_indices,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.over
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.onto,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.proper,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.away,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.dense_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.stage_assemble
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.stage] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.uniform
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.tail_over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.edge_over] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.tower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.uniform,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.stage_assemble] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.resolve_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Resolved.pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.resolve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.dimension_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.resolve_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.locally_constant] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.finite_part
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.dimension_part,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.NC.bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.normal_crossing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.finite_part,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.resolve_fibres,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.Family.tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.singular_crossing
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.normal_crossing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.hypersurface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.normal_crossing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.hypersurface_nc] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.remark_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.singular_crossing] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.model_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.local_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.singular_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.unlabelled_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.normal_crossing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.model_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.near_set
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel.normal_crossing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.LocalCrossing.on_good] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
