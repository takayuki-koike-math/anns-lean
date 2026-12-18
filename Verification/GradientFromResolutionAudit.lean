import ANNS.ChapterIII.GradientFromResolution
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.section_form
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.resolved_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.principal_resolution
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.gradient_inequality
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.theorem_2_57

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.section_form
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.InChart.monomial,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.unit_equation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.evaluate,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.unit_analytic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.monomial_value] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.resolved_at
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.resolved_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.normal_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.projection,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.section_form] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.principal_resolution
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput.resolve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.principal_coherent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.nonzero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.resolved_at] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.gradient_inequality
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.principal_resolution,`ANNS.ChapterIII.Gradient.formula_164,`ANNS.ChapterIII.Gradient.Monomial.gradient] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.theorem_2_57
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.GradientBridge.principal_resolution,`ANNS.ChapterIII.Gradient.theorem_2_57,`ANNS.ChapterIII.Gradient.Complexification.extend] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
