import ANNS.ChapterIII.ComplexSpacePotentials
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87_strict
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87_joint
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.embedding_independence
#print axioms ANNS.ChapterIII.Plurisubharmonic.Space.strict_joint_any
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.pull_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.reduction_global
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.manifold_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.manifold_Ck_strict
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.space_Ck_psh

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.on_reduction_set,`ANNS.ChapterIII.Plurisubharmonic.Space.Patch.window,`Oka.Stein.locallyClosed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87_strict
    [`ANNS.ChapterIII.Plurisubharmonic.Space.closed_iff,`ANNS.ChapterIII.Plurisubharmonic.Space.transport,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87_joint
    [`ANNS.ChapterIII.Plurisubharmonic.Space.closed_iff,`ANNS.ChapterIII.Plurisubharmonic.Space.restrict_joint,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.reduced_closed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.embedding_independence
    [`ANNS.ChapterIII.Plurisubharmonic.Space.strict_any,`ANNS.ChapterIII.Plurisubharmonic.Space.strict_joint_any,`ANNS.ChapterIII.Plurisubharmonic.Space.in_any,`ANNS.ChapterIII.Plurisubharmonic.Strict.StrictAt.correct,`ANNS.ChapterIII.Plurisubharmonic.Space.Patch.lift_map] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Space.strict_joint_any
    [`ANNS.ChapterIII.Plurisubharmonic.Strict.transverse_positive,`ANNS.ChapterIII.Plurisubharmonic.Strict.defect_zero,`ANNS.ChapterIII.Plurisubharmonic.Space.stable_smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.pull_psh
    [`ANNS.ChapterIII.Plurisubharmonic.Space.stable_ps,`ANNS.ChapterIII.Plurisubharmonic.proposition_2_83,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.reducedMap,`ANNS.ChapterIII.Plurisubharmonic.Space.hasLifts] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.reduction_global
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.same_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.on_reduction_set,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.fixed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.manifold_psh
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.same_manifold,`ANNS.ChapterIII.ComplexGeometry.Atlas.oka_psh,`ANNS.ChapterIII.Plurisubharmonic.Space.in_any] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.manifold_Ck_strict
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.oka_Ck_strict,`ANNS.ChapterIII.ComplexGeometry.Atlas.strict_coords,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.same_manifold] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.space_Ck_psh
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.psh_coords,`ANNS.ChapterIII.ComplexGeometry.Atlas.oka_Ck_psh,`ANNS.ChapterIII.ComplexGeometry.Atlas.same_atlas] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
