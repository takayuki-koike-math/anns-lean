import ANNS.ChapterIII.FiniteProjections
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.UnramifiedOn.sheets
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.example_2_42
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.no_branch
#print axioms ANNS.ChapterIII.Parametrization.formula_160
#print axioms ANNS.ChapterIII.Parametrization.projection_near
#print axioms ANNS.ChapterIII.Parametrization.ProjectionData.number
#print axioms ANNS.ChapterIII.Parametrization.ProjectionData.connected_source
#print axioms ANNS.ChapterIII.Parametrization.theorem_2_43
#print axioms ANNS.ChapterIII.Parametrization.Parametrized.finite_map
#print axioms ANNS.ChapterIII.Parametrization.Parametrized.analytic_exception
#print axioms ANNS.ChapterIII.Parametrization.Parametrized.dense
#print axioms ANNS.ChapterIII.Parametrization.Parametrized.unramified
#print axioms ANNS.ChapterIII.Parametrization.Parametrized.local_sheets
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.boxes
#print axioms ANNS.ChapterIII.Parametrization.Plane.plane_curve
#print axioms ANNS.ChapterIII.Parametrization.avoid_germ
#print axioms ANNS.ChapterIII.Parametrization.centered_dimension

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.UnramifiedOn.sheets
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.ChartOver.sheetIso,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.ChartOver.sheet_union,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.ChartOver.disjoint,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.ChartOver.backward] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.example_2_42
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.coordinate,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.ramifies,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.covered,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.off_zero,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.projection_connected,`isCoveringMapOn_npow,`ANNS.ChapterIII.Biholomorphic.local_inverse] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.no_branch
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.no_section,`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.connected] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.formula_160
    [`ANNS.ChapterIII.Parametrization.coordinates,`ANNS.ChapterIII.Parametrization.linear_dominant,`ANNS.ChapterIII.Parametrization.dominant_dimension,`ANNS.ChapterIII.Parametrization.finite_dimension,`ANNS.ChapterIII.Parametrization.prepare_linear,`ANNS.ChapterIII.Weierstrass.lemma_1_30,`ANNS.ChapterIII.Weierstrass.theorem_1_29,`Ideal.exists_ltSeries_of_hasGoingUp,`Oka.Third.Small.step,`Oka.Third.Small.rotate] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.projection_near
    [`ANNS.ChapterIII.Parametrization.local_sheet,`ANNS.ChapterIII.Parametrization.simple_graph,`ANNS.ChapterIII.Implicit.block_inverse,`Oka.Third.Chart.dense,`Oka.Third.Chart.right] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.ProjectionData.number
    [`ANNS.ChapterIII.Parametrization.count_lower,`ANNS.ChapterIII.Parametrization.count_upper,`ANNS.ChapterIII.Parametrization.lifts_of_frequent,`ANNS.ChapterIII.Parametrization.analytic_interior,`Oka.FiniteMap.local_image] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.ProjectionData.connected_source
    [`ANNS.ChapterIII.Parametrization.prime_separation,`ANNS.ChapterIII.Parametrization.flag_zero,`ANNS.ChapterIII.Parametrization.ProjectionData.side_near,`ANNS.ChapterIII.Parametrization.away_connected,`Oka.Extension.riemann,`Oka.Third.Chart.clears] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.theorem_2_43
    [`ANNS.ChapterIII.Parametrization.formula_160,`ANNS.ChapterIII.Parametrization.boxes_of_chart,`ANNS.ChapterIII.Parametrization.stable_degree,`ANNS.ChapterIII.Parametrization.in_boxes,`ANNS.ChapterIII.Parametrization.parametrize,`ANNS.ChapterIII.Parametrization.ProjectionData.number,`ANNS.ChapterIII.Parametrization.ProjectionData.connected_source,`Oka.Third.PrimitiveModel.chart,`Oka.Third.Dominant.primitive,`Oka.Third.Chart.dense,`Oka.Third.Chart.denominator,`Oka.Third.Small.step,`Oka.Third.Small.rotate,`Oka.FiniteMap.local_image,`Oka.Extension.riemann,`Oka.Third.Chart.clears,`ANNS.ChapterIII.Weierstrass.lemma_1_30,`ANNS.ChapterIII.Weierstrass.theorem_1_29,`ANNS.ChapterIII.Implicit.block_inverse,`Ideal.exists_ltSeries_of_hasGoingUp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`Oka.Third.parametrization]
  checkReferences `ANNS.ChapterIII.Parametrization.Parametrized.finite_map
    [`ANNS.ChapterIII.Parametrization.Parametrized.finite,`ANNS.ChapterIII.Parametrization.Parametrized.surjective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.Parametrized.analytic_exception
    [`ANNS.ChapterIII.Parametrization.Parametrized.exceptional] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.Parametrized.dense
    [`ANNS.ChapterIII.Parametrization.ProjectionData.dense_source] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.Parametrized.unramified
    [`ANNS.ChapterIII.Parametrization.RegularProjection.embedding,`ANNS.ChapterIII.Parametrization.RegularProjection.pure_dimension,`ANNS.ChapterIII.Parametrization.RegularProjection.manifold,`ANNS.ChapterIII.Parametrization.RegularProjection.unramified,`ANNS.ChapterIII.Parametrization.ProjectionData.cover,`ANNS.ChapterIII.Parametrization.projection_cover,`IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.Parametrized.local_sheets
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.UnramifiedOn.sheets,`ANNS.ChapterIII.Parametrization.RegularProjection.unramified] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.boxes
    [`ANNS.ChapterIII.Parametrization.theorem_2_43,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.theorem_2_43,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.irreducible_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.analytic_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.reducedRing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.prime_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.Plane.plane_curve
    [`ANNS.ChapterIII.Parametrization.Plane.isolated,`ANNS.ChapterIII.Parametrization.Plane.prime,`ANNS.ChapterIII.Parametrization.Plane.ideal_locus,`ANNS.ChapterIII.Parametrization.Plane.dimension,`ANNS.ChapterIII.Weierstrass.theorem_1_33,`Oka.Nullstellensatz.radical_iff,`ANNS.ChapterIII.Parametrization.boxes_of_chart,`Oka.Third.PrimitiveModel.chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.avoid_germ
    [`ANNS.ChapterIII.Parametrization.avoid_equation,`Oka.Third.Dominant.avoid,`ANNS.ChapterIII.Parametrization.boxes_of_chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Parametrization.centered_dimension
    [`ANNS.ChapterIII.Parametrization.centered_ideal,`ANNS.ChapterIII.Parametrization.eventually_center] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
