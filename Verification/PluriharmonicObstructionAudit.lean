import ANNS.ChapterIII.PluriharmonicObstruction
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.exercise_2_78_i
#print axioms ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.formula_170
#print axioms ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.split_iff_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.exercise_2_78_contractible
#print axioms ANNS.ChapterIII.Pluriharmonic.Punctured.exercise_2_78_ii
#print axioms ANNS.ChapterIII.Pluriharmonic.Punctured.exercise_2_79
#print axioms ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.quotient_finrank
#print axioms ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.quotientInjection_injective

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.exercise_2_78_i
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.AsRealPart.half,`ANNS.ChapterIII.ComplexGeometry.Atlas.exact_iff_split] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.formula_170
    [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.pair_kernel,`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.q_local,`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.linear_exact_of_sections] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.split_iff_singular
    [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.split_iff_zero,`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.singularObstruction,`ANNS.ChapterIII.ComplexGeometry.Atlas.locally_path_connected] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.exercise_2_78_contractible
    [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.split_iff_singular,`ANNS.AlgebraicTopology.singularCohomology_positive_of_contractible] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Pluriharmonic.Punctured.exercise_2_78_ii
    [`ANNS.ChapterIII.Pluriharmonic.Punctured.logNorm_pluri,`ANNS.ChapterIII.Pluriharmonic.Punctured.logNorm_period] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Pluriharmonic.Punctured.exercise_2_79
    [`ANNS.ChapterIII.Pluriharmonic.Punctured.remove_jump,`ANNS.ChapterIII.Pluriharmonic.Punctured.logNorm_period,`ANNS.ChapterIII.Pluriharmonic.Punctured.Represents.period_formula] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.quotient_finrank
    [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.quotient,`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.normalized_surjective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.quotientInjection_injective
    [`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.quotientInjection,`ANNS.ChapterIII.ComplexGeometry.HarmonicSequence.split_iff_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
