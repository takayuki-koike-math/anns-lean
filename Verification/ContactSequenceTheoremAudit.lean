import ANNS.ChapterIII.ContactSequenceTheorem
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.germ_spreads
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_section
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_mul
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueVector_tendsto
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_mapped_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_limit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.away_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_limit_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pivot_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pivot_span
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.correct_ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.correct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.values
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.project
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.compare
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_system
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_values
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_germs
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_tuple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.recognize_panel
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_equal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_comm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_variable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_down
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_down
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_tuple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.preimage_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.full_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.regular_parameter
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.recognize_panel
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.congruent_panel
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.away_surjective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.cancel_post
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.congruent_away
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.divide_exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.control
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.sequence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.derivative
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.fixed_locus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.after_sequence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.same_centers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_strict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_after
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_control
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.common_squares
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pull_along_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_along_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_family_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.fixed_along_pair
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.common_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.index_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.family_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.family_blow
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.family_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.sequence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.change_after
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.open_slice_of_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.coeff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.labels
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.order
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.through
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.matched
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.matched
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.fixed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.factor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.support_last
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.over_slices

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_section
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.germ_spreads] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_at
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_section] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_mul
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_section] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_map
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_section] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueVector_tendsto
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_continuous] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_mapped_chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_map,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_limit_over
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_limit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.away_injective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pivot_span
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pivot_unit] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.correct_ratio
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pivot_span] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.correct
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.correct_ratio] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.values
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_mul] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.compare
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.correct,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.unique] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_values
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_system] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_germs
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_system] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueNear_mapped_chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.recognize_panel
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueVector_tendsto,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_limit_over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.values,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_values,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.project] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_variable
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_comm] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_regular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_variable,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_bijective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_ideal
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_comm,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_variable] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_down
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_equal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_comm] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_down
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_down] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_tuple
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_germs,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.inCoordinates_variable,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_down] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.regular_parameter
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.full_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.recognize_panel
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.valueVector_tendsto,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_limit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.preimage_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.values,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_values,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.project,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.away_injective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.congruent_panel
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.panel_tuple,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.correct,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chartTuple_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.recognize_panel,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_tuple,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.RatioSystem.unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.regular_parameter] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.congruent_away
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.away_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.cancel_post,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.away_surjective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.blow
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.congruent_panel,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.congruent_away] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.control
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.divide_exceptional] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.sequence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.cancel_post,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.control] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.derivative
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.sequence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.fixed_locus
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.derivative] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.after_sequence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.derivative] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.same_centers
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.after_sequence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_after
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_strict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_control
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_exceptional] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_family_pair
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_along_pair] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.blow
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.common_squares,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_along_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.fixed_along_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_control,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pull_along_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.same_after,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_family_pair] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.common_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pull_along_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.fixed_along_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_family_pair] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.sequence
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.blow] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.change_after
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.sequence] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.slice
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.open_slice_of_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.order
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.coeff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.fixed
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.matched] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.over
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.factor] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.over_slices
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.change_after,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.slice,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.through,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.coeff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.labels,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SliceChange.fixed,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Route.Follow.support_last] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
