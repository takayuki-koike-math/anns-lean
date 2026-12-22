import ANNS.ChapterIII.MonomialSeparation
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.equations
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Equations.germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Equations.product_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.presentation
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Equations.generators
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.minima_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.below
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_basis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.nonempty_basis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.minimal_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.basis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.coherence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.ideal_coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.finite_system
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.system_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.system_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.system_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.resolution
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.resolution
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.function_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.span_terms
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinate_stalk
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinates_2_71
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.equal_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.equal_restrictions
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.near_2_71
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.chart_2_71
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.power_term
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_stalk
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_log
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.one_blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinate_powers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.seam_subset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.incomparable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.covered
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.point_branch
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.single_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.smooth_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.complex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.red
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.embed_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.member
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.regular_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.singular_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.smooth_union
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.no_seam
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.smooth_inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.stratum_seam
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.center_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.center_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.center_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.center_image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.mem_carried
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.some_carried
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.none_carried
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.strict_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.restrict_step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.seam_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.seam_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.marks_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.initial
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.marked_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.singular_sub
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.transform
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.pending_symm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.none_pending
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.pair_choice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.pending_sub
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.decrease
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.Run.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.Run.steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.Run.over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.pair_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.by_count
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.finite_separation
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.pending_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.choose_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.finite_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.coordinate_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.reduced_model_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.model_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.window
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.extension_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.insert_coord
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.insert_base
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.insert_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.insert_last
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.insert_first
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.project_slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.slice_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.slice_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.slice_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.slice_origin
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.trace_slots
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.slice_axes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.from_axes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.trace_stratum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.in_slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.trace_union
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.residual_boundary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.residual_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.Labelled.simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.final_labels
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.final_simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.marked_resolution
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.resolve_all
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.selected_chosen
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.chosen_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.resolve_selected
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.resolve_simple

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.coherence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.coherent] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.ideal_coherent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.presentation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.coherence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.resolution
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.finite_basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.coherence,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.resolve] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.resolution
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.presentation] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinates_2_71
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinate_stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.ideal_coherent] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.near_2_71
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.equal_restrictions,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Presented.resolution] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.chart_2_71
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.near_2_71,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinate_stalk] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.missing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.pull_tied] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.one_blow
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.blow] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.coordinate_powers
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.one_blow,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Boundary.power_stalk] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.singular_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.regular_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.restrict_step
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.strict_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.center_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.center_dense] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.by_count
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.decrease,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.marked_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.restrict_step] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.finite_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.choose_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.finite_separation] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.trace_stratum
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.from_axes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.slice_axes] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.final_labels
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.residual_boundary,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.residual_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.marked_resolution
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.by_count,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.final_labels] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.resolve_selected
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.chosen_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.resolve_all] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.resolve_simple
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.resolve_selected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.Run.steps,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.Run.over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Separation.Labelled.simple] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
