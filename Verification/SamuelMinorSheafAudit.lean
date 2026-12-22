import ANNS.ChapterIII.SamuelMinorSheaf
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_rows
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_columns
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.array_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.total_weight
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.weight_product
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.weight_det
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.clears_iff_raised
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.term_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.scaled_det
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selected_once
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selected_count
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selection_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.expansion_bound
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.pivot_order
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.residual_order
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.recover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.recover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.improve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.identity
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.start
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.base_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.base
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.column_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.full_table
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.coefficients
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.product_step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.transfer
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.multiply
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.products_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate_entries
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.expand_det
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate_det
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_span
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minor_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.distinct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minor_size
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.operator
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.operators_mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.differentiate_op
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.differentiate_span
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.change_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.change
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_rows_dep
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.rows_det
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le_of_matrix
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_sub
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.intrinsic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.pull_det
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_congr
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minor_section_any
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.common_functions
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Spans.cut
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.spans_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.model_description
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.local_model
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_local
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_coherent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_kept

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_columns
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_rows] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.array_sum
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_columns] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.weight_product
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.total_weight] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.weight_det
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.weight_product] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.term_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.weight_det] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selected_count
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selected_once] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selection_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selected_count,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.term_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.expansion_bound
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.array_sum,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.selection_bound] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.pivot_order
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.columns,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Columns.column_weight] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.residual_order
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.columns,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Columns.restore] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.recover
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.pivot_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.residual_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.clears_iff_raised,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.scaled_det,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.expansion_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.quotient,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.residual,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.decompose] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.recover
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Square.recover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.ranks_away,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.origin,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.square] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.improve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.recover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.minimum] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.base_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.identity,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Passage.recover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.start] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.base
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Threshold.base_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.product_step
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.last,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.add] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.transfer
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.product_step] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.multiply
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.coefficients,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.transfer] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.multiply,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.column_sum] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate_entries
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.expand_det
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_columns] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate_det
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate_entries,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.expand_det] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_span
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.generate_det,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.products_mem] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minor_mem
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minor_size
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.distinct] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.operators_mono
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.operator] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.differentiate_op
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.operator] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.differentiate_span
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.differentiate_op,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.operators_mono] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.change_mem
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.operator,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.differentiate_span] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.change
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.change_mem] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.rows_det
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.sum_rows_dep] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le_of_matrix
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_sub
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le_of_matrix,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.rows_det] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_sub] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.intrinsic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_sub] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_map
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.intrinsic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.pull_det] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_congr
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_map] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.spans_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.full_table,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.common_functions,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minor_section_any,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.unit_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.model_description
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minor_section_any,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.intrinsic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Axes.minors_span] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.local_model
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.spans_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.model_description,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.Spans.cut] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorIdeal_map] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_local
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.local_model,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSystem_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_kept
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel.minorSheaf_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
