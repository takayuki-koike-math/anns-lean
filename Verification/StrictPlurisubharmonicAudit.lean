import ANNS.ChapterIII.StrictPlurisubharmonic
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.strict_chart_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.strict_perturb_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.strict_hessian
#print axioms ANNS.ChapterIII.Plurisubharmonic.Strict.strict_form
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.psh_convex_real
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.convex_scalar
#print axioms ANNS.ChapterIII.Plurisubharmonic.Jensen.extend_limit
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.scalar_matrix
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.example_4_8
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.multi_matrix
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.strict_multi
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.mini_4_10
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.example_4_9
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.tube_convex
#print axioms ANNS.ChapterIII.Plurisubharmonic.Chain.strict_potential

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.strict_chart_iff
    [`ANNS.ChapterIII.Plurisubharmonic.Strict.StrictAt.pull,`ANNS.ChapterIII.Plurisubharmonic.proposition_2_83] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pure.strict_perturb_iff
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.strict_perturb_iff,`ANNS.ChapterIII.ComplexGeometry.Atlas.smooth_cutoff,`ANNS.ChapterIII.ComplexGeometry.Atlas.StrictPshOn.perturb_compact,`ANNS.ChapterI.mini_exercise_3_3_i,`generalized_tube_lemma] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.strict_hessian
    [`ANNS.ChapterIII.Plurisubharmonic.Strict.strict_iff_at,`ANNS.ChapterIII.Plurisubharmonic.proposition_2_81] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Strict.strict_form
    [`ANNS.ChapterIII.Plurisubharmonic.Strict.strict_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.psh_convex_real
    [`ANNS.ChapterIII.Plurisubharmonic.Jensen.real_comp,`ANNS.ChapterIII.Plurisubharmonic.Jensen.circle,`ConvexOn.map_set_average_le,`ANNS.ChapterIII.Plurisubharmonic.decreasing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.convex_scalar
    [`ANNS.ChapterIII.Plurisubharmonic.Jensen.scalar,`ANNS.ChapterIII.Plurisubharmonic.Jensen.extended] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Jensen.extend_limit
    [`tendsto_atBot_ciInf] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.scalar_matrix
    [`ANNS.ChapterIII.Plurisubharmonic.Chain.chain_scalar,`ANNS.ChapterIII.Jet.sndD_comp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.example_4_8
    [`ANNS.ChapterI.example_4_8_i,`ANNS.ChapterI.example_4_8_ii,`ANNS.ChapterI.example_4_8_iii,`ANNS.ChapterI.proposition_4_7_ii] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.multi_matrix
    [`ANNS.ChapterIII.Plurisubharmonic.Chain.multi_pull,`ANNS.ChapterIII.Plurisubharmonic.Chain.four_hessian] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.strict_multi
    [`ANNS.ChapterIII.Plurisubharmonic.Chain.weighted_pos,`ANNS.ChapterIII.Plurisubharmonic.Chain.outer_matrix_nonneg,`ANNS.ChapterI.proposition_4_7_i] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.mini_4_10
    [`ANNS.ChapterIII.Plurisubharmonic.Chain.strict_multi,`ANNS.ChapterIII.Plurisubharmonic.Chain.log_partial_pos] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.example_4_9
    [`ANNS.ChapterIII.Plurisubharmonic.Chain.strict_multi,`ANNS.ChapterIII.Plurisubharmonic.Chain.reg_sum,`ANNS.RegularizedMax.Kernel.regularized_add] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.tube_convex
    [`ANNS.ChapterI.proposition_4_7_i,`ANNS.ChapterIII.Plurisubharmonic.Chain.tube_quad] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Chain.strict_potential
    [`ANNS.ChapterI.mini_exercise_4_10_ii,`ANNS.ChapterIII.Plurisubharmonic.Chain.tube_strict] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
