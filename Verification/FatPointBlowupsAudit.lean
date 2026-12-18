import ANNS.ChapterIII.FatPointBlowups
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.nonradical
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.first_principal_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.second_invertible
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.weighted_divisor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.example_2_74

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.nonradical
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.radical_I,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.germ_I,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.germ_J,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.PlanePair.thickened_axis] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.first_principal_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.not_principal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.first_left,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.first_right,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.nonprincipal_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.principal_open] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.second_invertible
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.second_left,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.second_right,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.first_principal_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.invertible_of_principal_stalks] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.weighted_divisor
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.chart_divisor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.weights,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.read_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.divisor_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.snc,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.example_2_74
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.first_not_log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.second_log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.radical_log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.first_fails,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.stages,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.reduced_invertible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.second_invertible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.normal,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
