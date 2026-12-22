import ANNS.ChapterIII.PluriharmonicFunctions
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_75
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.pluri_ddc
#print axioms ANNS.ChapterIII.Pluriharmonic.Metrics.hodge_harmonic
#print axioms ANNS.ChapterIII.Pluriharmonic.Metrics.not_pluriharmonic
#print axioms ANNS.ChapterIII.Pluriharmonic.Metrics.native_lap
#print axioms ANNS.ChapterIII.Pluriharmonic.Metrics.green_identity
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_77
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_77_complex
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.imaginary_unique
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.pluri_global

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_75
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.pluri_iff,`ANNS.ChapterIII.Pluriharmonic.at_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.pluri_ddc
    [`ANNS.ChapterIII.Pluriharmonic.ddc_iff,`ANNS.ChapterIII.ComplexGeometry.Atlas.pluri_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Pluriharmonic.Metrics.hodge_harmonic
    [`ANNS.ChapterIII.Pluriharmonic.Metrics.hodge_trace,`ANNS.ChapterIII.Pluriharmonic.Metrics.harmonic] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Pluriharmonic.Metrics.not_pluriharmonic
    [`ANNS.ChapterIII.Pluriharmonic.Metrics.h_entry,`ANNS.ChapterIII.Pluriharmonic.at_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Pluriharmonic.Metrics.native_lap
    [`ANNS.ChapterIII.Pluriharmonic.Metrics.native_operator,`ANNS.ChapterIII.Pluriharmonic.Metrics.native_gram,`ANNS.ChapterIII.Pluriharmonic.Metrics.conformal_laplacian,`ANNS.ChapterIII.Pluriharmonic.Metrics.factor_rd] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Pluriharmonic.Metrics.green_identity
    [`ANNS.GreeneWu.Divergence.Good.real_green,`ANNS.ChapterIII.Pluriharmonic.Metrics.metric_good,`ANNS.ChapterIII.Pluriharmonic.Metrics.conformal_laplacian] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_77
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.PluriharmonicOn.split_near,`ANNS.ChapterIII.Pluriharmonic.On.primitive,`ANNS.ChapterIII.Pluriharmonic.At.closed,`Oka.Cauchy.analyticOnNhd_of_differentiableOn] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_77_complex
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.PluriharmonicOn.split_near,`ANNS.ChapterIII.Pluriharmonic.On.primitive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.imaginary_unique
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Good.real_unique_near] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.pluri_global
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.pluri_smooth,`ANNS.ChapterIII.ComplexGeometry.Atlas.PluriharmonicOn.smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
