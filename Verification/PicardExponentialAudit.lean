import ANNS.ChapterIII.PicardExponential
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_192
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_193
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_194
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.ReducedLine.c1_eq_iff_isomorphic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.ReducedLine.chart_value
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Manifold.c1_eq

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_192
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.exp_kernel,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Graph.kernel,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.slope_unit,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.exponential_epi,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.log_stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Graph.unique,`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.local_ext,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.exp_add,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.on_quotient,`ANNS.ChapterII.Transition.exact_of_sections] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_193
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_192,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.picIso,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.c1_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.toPic_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.obstruction_iff,`ANNS.ChapterII.Ringed.Descent.remark_3_104] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_194
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.periodMap_surjective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.periodMap_kernel,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.c1_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.toPic_iff,`QuotientAddGroup.quotientKerEquivOfSurjective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.ReducedLine.c1_eq_iff_isomorphic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.c1_forget,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.same_boundary,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.c1_continuous,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.evaluated_cech,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.lineCech_apply,`ANNS.ChapterII.ExponentialSequence.example_3_86] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.ReducedLine.chart_value
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.transition,`ANNS.ChapterII.Ringed.RankDescent.Cocycle.line_transition,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.eval_g] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Manifold.c1_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.c1_presentation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Manifold.transition_frame,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.cech_transition,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.c1,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.valueDiagram] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
