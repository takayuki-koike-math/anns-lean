import ANNS.ChapterIII.WeilDivisorCurrents
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Family.continuous
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.positive
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.measures
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.small
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.single_on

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.family_exists,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_hom,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.source_of_resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Family.continuous
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.on_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Family.sum_on] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.closed
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Family.total_closed,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.positive
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Family.positive,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.measures
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Family.total_measures,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.measures] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.small
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.prime_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.zero_source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.active_of] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.smooth_source,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.of_active_sources] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.add
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Active.common,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.Family.add] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.single_on
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.single_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.compare_on,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.zsmul] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
