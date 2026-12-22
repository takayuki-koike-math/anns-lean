import ANNS.ChapterIII.CurveResolutionTower
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.annihilated
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.detect
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.detect_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.read_congr
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.read_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.read_app
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.read_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.detect_read
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.separated
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.lift_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.vanish
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_vanish
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.regular_generator
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.invertible_reduced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.invertible_on_reduced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.away_of_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.outside_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.away_of_blowup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.over_of_blowup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.vanish_image
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.factor_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.through
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.closed_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.proper_cancel
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.proper_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_universal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_blowup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.restrict_blowup
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.restrict_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.HasPoint.stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.fiber_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.HasPoint.closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.HasPoint.extend
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.point_from_domains
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.point_at_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.overlap_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.same
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.fn_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.pre_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.transfer
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.local_match
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.match_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.window_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.pull_exists
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.match_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.pull_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.naturality
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.germ_unit
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.at_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.local_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.read_scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.map_on
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.hom_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.Family.glue
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.assemble
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.lift_global
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.local_off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.universal_at_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.tuple_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.quotient_map
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.local_tuple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.exists_tuple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.map_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.pivot
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.offset_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.generating
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.restrict_divides
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.divide_simultaneous
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.ratios
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.admitted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.contains
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.formula
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.value_offset
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.lead
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.other
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.offset_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.last_row
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.first_row
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.local_ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.local_at_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.point_universal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.on_domain
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.singular_step
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.regular_generators
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.regular_principal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.nonprincipal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.germs_ext
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FullAt.surjective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FullAt.single
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FullAt.bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.not_full
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.stalk_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.acc
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.scalar
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.level_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.full_of_le
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.level_lt
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.finite_lift
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.finite_factor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.principal_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.lifts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.increase
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Lifted.over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.maximize
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Lifted.finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Lifted.regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Lifted.manifold
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.smooth_off_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.finite_sequence
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.chart_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.discrete_normal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.simple_above
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.finite_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.compact_singular_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.compact_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.charts
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.on_range
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.modification
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.lifted
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.arrow_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.restricted_base
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.restricted_iso
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.over_open
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.of_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.tail_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.tail
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.tail_empty
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.finite_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.normalization_steps
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.singular_above
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.first
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.available
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.Move.stage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.Move.over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.monotone
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.stabilizes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.cleared
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.remaining
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.centers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.exists_tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.stationary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.normalization_tower
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.desingularization_input
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.remark_2_72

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_blowup
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_universal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.invertible_on_reduced] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.point_universal
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.local_at_center,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Descent.universal_at_center] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.singular_step
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.point_universal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.strict_blowup] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.maximize
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.acc] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Lifted.regular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.increase,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.singular] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.compact_singular_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.finite_sequence,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.simple_above] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.normalization_steps
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.finite_steps,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.maximize] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.available
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.first,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.increase,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates.singular] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.cleared
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.stabilizes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.acc] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.normalization_tower
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.exists_tower,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.available,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.cleared,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.FiniteChange.tail,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.simple_above] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.desingularization_input
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.normalization_tower] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]

set_option maxHeartbeats 0 in
run_cmd do
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.remark_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.normalization_tower,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.CurveBlowup.Exhaustion.remaining] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationWithGluing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
