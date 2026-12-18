import ANNS.ChapterIII.PointTransforms
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.power_test
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_blowdown
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.formula_166
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.next_center
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.cusp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.line
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Power.isPull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Power.distinction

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.power_test
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.fiber_powers,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_point,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_of_lifts,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.TestMap.arc_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lifted_order,`ANNS.ChapterIII.VanishingOrder.le_pointOrder_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_blowdown
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Reflects.post,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.ray_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.probeArc,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.chart_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.chart_surjective,`ANNS.ChapterIII.ComplexGeometry.Tautological.surjective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_simple
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.exceptional_codim,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.smooth_exceptional,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.of_frame,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.range_irreducible,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.projective_irreducible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.formula_166
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_add,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.reflects_blowdown,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Reflects.coeff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.order_equation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.IsPull.ideal_eq,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.next_center
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_weil,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_comp,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.cusp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.formula_166,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_cusp,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.order_origin,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.line
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.formula_166,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.divisor_axis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Plane.line_order,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Power.isPull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.pull_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.carries_read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Power.distinction
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Power.output_divisor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Multiplicity.divisor_z,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
