import ANNS.ChapterIII.LogarithmicPoles
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lift_family
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.logSections_zero_locus
#print axioms ANNS.ChapterIII.Plurisubharmonic.Poles.compose_eq
#print axioms ANNS.ChapterIII.Plurisubharmonic.Poles.log_sum_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.log_sum_on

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lift_family,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.log_sections_on,`ANNS.ChapterIII.Plurisubharmonic.Poles.log_sum_psh,`ANNS.ChapterIII.Plurisubharmonic.Jensen.extended,`ANNS.OneVariable.mini_exercise_9_5_subharmonic,`ANNS.ChapterI.mini_exercise_4_10_i] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lift_family
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lift_function,`ANNS.ChapterIII.Plurisubharmonic.Space.Patch.represent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.value_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.logSections_zero_locus
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.logSections_pole,`ANNS.ChapterIII.Plurisubharmonic.Poles.pole] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Poles.compose_eq
    [`ANNS.ChapterIII.Plurisubharmonic.Poles.sum_limit,`ANNS.ChapterIII.Plurisubharmonic.Poles.exp_cut,`ANNS.ChapterIII.Plurisubharmonic.Poles.potential_lt] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Poles.log_sum_psh
    [`ANNS.ChapterIII.Plurisubharmonic.decreasing,`ANNS.ChapterIII.Plurisubharmonic.Poles.chi_mono,`ANNS.ChapterIII.Plurisubharmonic.Poles.log_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.log_sum_on
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.log_sum_at,`ANNS.ChapterIII.Plurisubharmonic.Poles.log_sum_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
