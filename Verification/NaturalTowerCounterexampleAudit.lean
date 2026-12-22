import ANNS.ChapterIII.NaturalTowerCounterexample
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.coords_inj
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.first_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shape_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_complex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_reduced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.side
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_coords
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_coords
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_tendsto
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.dense_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.maps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_coords
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_mark
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.lower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.parametrization_analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.position
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.commutes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.plus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.minus
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.inside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.avoids
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.arcs
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.two_branches
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.HighZero.factor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.HighZero.expansion
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.section_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.difference_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.variableAt_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shift_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.difference
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.unit_at_mark
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_offsets
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.ambient_maximal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_maximal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.link_image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.contact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.trial
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.unbounded
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.obstruction
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.no_input
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.entire_exists
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.counterexample
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.not_desingularizationInput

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_complex
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shape_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_reduced
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shape_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.side
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shape_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.side,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.coords_inj,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_coords] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_tendsto
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_coords] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.dense_off
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_tendsto,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_coords,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_coords] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.maps
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shape_analytic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_coords
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.maps] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_mark
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_coords,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_coords] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.position
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_reduced] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.commutes
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.position,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_coords] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.plus
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.position,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.first_mem] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.minus
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.position,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.first_mem] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.inside
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.side,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.plus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.minus] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.avoids
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.first_mem,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.side,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.plus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.minus] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.arcs
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_tendsto,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.plus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.arc_coords,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.minus] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.two_branches
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.arcs,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.inside,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.dense_off,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.avoids,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Arcs.both] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.HighZero.expansion
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.HighZero.factor] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.difference_value
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_scalar,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.variableAt_value
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shift_value
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_scalar,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.variableAt_value] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.difference
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.section_ext,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.difference_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.position,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shift_value] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.unit_at_mark
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shift_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_coords] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_offsets
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.atPoint_pull,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_mark,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_coords,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_coords,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.section_ext,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.shift_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.variableAt_value] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_maximal
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.ambient_maximal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_offsets] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.link_image
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.difference,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.link_maximal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.commutes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.unit_at_mark] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.contact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.difference,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.test_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.dense_off,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.link_image,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.commutes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.avoids,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.difference_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.position,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.mark_coords] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.trial
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.two_branches,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.contact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.commutes] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.unbounded
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.HighZero.expansion,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.Expansion.trial] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.obstruction
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.unbounded,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Unbounded.no_tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.no_input
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.unbounded,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Unbounded.no_input] []

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.entire_exists
    [`Oka.Grauert.GlobalZeros.taylor_orders] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.counterexample
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.entire_exists,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.obstruction,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Detects.reached,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.surface_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.surface_complex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.singular_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.detects] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.not_desingularizationInput
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.entire_exists,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets.no_input,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Unbounded.no_input] []
