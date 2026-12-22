import ANNS.ChapterIII.ContactTransportTheorem
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.le_homogenize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_derivative
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_power_le_homogenize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Dominates.same_sup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Dominates.multiply
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_equiv
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.diff_sup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_first
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_sup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_product
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.mul_sub
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_add_product
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_stable
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_homogenize_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_last
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_twice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_absorb
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_contact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogeneous_coefficient
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_along
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_adapted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.homogenized
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.scale
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_const
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.scale_coord
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_coord
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_const
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_coord
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.on_parameters
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_mem
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.formula
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.congruent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.map_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.equal_of_inclusion
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.map_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_self
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_constant
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_ideal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_diff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.refl
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.symm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.trans
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.precomp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.postcomp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.equal_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.equal_restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.homogenize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.transport_data
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_maximal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.parameters
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pull_coordinate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.parametrize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_parameters
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.congruent
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.principal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.outside
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.labels
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.simultaneous
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_read
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_parameters
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_separate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_germ_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.section_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.propagate
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.le_sup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.symm
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.trans
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.mono
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.postcomp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_sup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.of_image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.around
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.same_inverse
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.homogenize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.common_complement
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SharedParameters.difference
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.shared_of_basis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.shared_parameters
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.equal_on_image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.equal_on_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.labels_on_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SharedParameters.change
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.change
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.fix
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.same_preimage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.equal_on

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_power_le_homogenize
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_derivative] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_equiv
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.le_homogenize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Dominates.same_sup,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Dominates.multiply] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_sup
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_first,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.diff_sup] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_product
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_first] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_add_product
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_sup,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_product,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.mul_sub] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_stable
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_derivative,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_add_product,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.le_homogenize] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_homogenize_le
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_add_product,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_stable] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_last
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.le_homogenize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_derivative,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_homogenize_le] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_twice
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_last,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_mono] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_absorb
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_derivative,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.first_homogenize_le] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_contact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_last] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogeneous_coefficient
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_equiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_along
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_equiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_adapted
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_equiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.homogenized
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_contact] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_zero
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_add] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_const
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_zero] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.scale_coord
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.scale,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_add,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_zero] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_coord
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.scale_coord] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_add
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_add] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_const
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_const] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_coord
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_coord] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_mem
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.on_parameters,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_const,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_coord] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.formula
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_sum,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.remainder_mem] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.congruent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.formula] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.map_le
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.formula,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.term_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.map_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.equal_of_inclusion,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.map_le] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_map
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.map_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_power_le_homogenize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_absorb] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.precomp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_diff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_comp] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.postcomp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_diff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_comp] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.equal_restrict
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.equal_near] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.homogenize
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_map,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_bijective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_constant] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.last_power_le_homogenize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_support,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_equiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_support] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.transport_data
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_last] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.equal_restrict,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.homogenize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.transport_data] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.parameters
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_diff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor.on_parameters,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_constant,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_maximal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_center
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pull_coordinate] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.parametrize
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.restrict_center,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_comp] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_parameters
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.parametrize] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.congruent
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.parameters,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.principal
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.outside
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.labels
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.principal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.outside] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.simultaneous
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.equal_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.congruent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.homogenize,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.principal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.labels] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_value
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_self,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_read] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_parameters
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_read] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_separate
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_value] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_separate,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.parameters,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.chart_parameters,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_constant,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_germ_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.section_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_germ_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_self] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.propagate
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.section_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.of_chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.restrict
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.precomp] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.restrict
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.le_sup
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.pointMap_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.mono
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.mono] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.postcomp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.postcomp] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_le
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.le_sup] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_sup
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_le] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.pull_sup] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.of_image
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.restrict] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.around
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.propagate,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.of_image] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.homogenize
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.derived_support,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.homogenize_pull] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.shared_of_basis
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.common_complement] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.shared_parameters
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.shared_of_basis] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.equal_on_chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.equal_on_image] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.labels_on_chart
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.equal_on_chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SharedParameters.change
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.match_parameters,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SharedParameters.difference,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Matching.simultaneous,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CongruentAt.propagate,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.FiniteIdeal.transport_data,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.labels_on_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.of_image] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Contact.change
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.shared_parameters,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.SharedParameters.change] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.same_preimage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.AgreeOn.same_inverse] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.equal_on
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.EquationChange.fix] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
