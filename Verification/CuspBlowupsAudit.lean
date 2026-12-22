import ANNS.ChapterIII.CuspBlowups
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.coefficients
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.tangency_not_normal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.triple_not_normal
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.formula_169
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_exceptional
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_cusp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.different
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.snc
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.example_2_73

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.coefficients
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.tangent_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.triple_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Panel.graph_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Panel.first_map,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Panel.second_map] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.tangency_not_normal
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.surface_branches,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.parameter_factor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.PlanePair.graph_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.PlanePair.thickened_axis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.c₁_uv,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.triple_not_normal
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.surface_branches,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.InChart.radical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.c₂_ab,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.PlanePair.v_ndvd_u,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.formula_169
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.total_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.third_divisor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Panel.formula,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.triple_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.tangent_order,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_exceptional
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.contracted₁,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.contracted₂,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.contracted₃,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.read_exceptional,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.push_cusp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.strict_cusp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.strict_eq,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.different
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Panel.three,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Panel.infinity] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.snc
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.normal₃,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.c₃_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.e₁_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.e₂_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.first_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.second_chart,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.example_2_73
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.pulled_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.snc,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.stages,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_of_steps,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
