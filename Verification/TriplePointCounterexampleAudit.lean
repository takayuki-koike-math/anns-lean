import ANNS.ChapterIII.TriplePointCounterexample
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.question_2_92
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.counterexample
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.psh_both
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.presentation
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.any_embedding
#print axioms ANNS.ChapterIII.Plurisubharmonic.TriplePoint.ambient_signs
#print axioms ANNS.ChapterIII.Plurisubharmonic.TriplePoint.potential_psh
#print axioms ANNS.ChapterIII.Plurisubharmonic.TriplePoint.uniform_window
#print axioms ANNS.ChapterIII.Plurisubharmonic.TriplePoint.strict_off
#print axioms ANNS.ChapterIII.Plurisubharmonic.TriplePoint.immersion
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.smooth_reduction_point
#print axioms ANNS.ChapterIII.Plurisubharmonic.Space.ph_in_any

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.question_2_92
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.counterexample,`ANNS.ChapterIII.Plurisubharmonic.Space.ph_C1,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.closed_ph] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.counterexample
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.no_C1,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.psh_both,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.singular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.psh_both
    [`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.ambient_signs,`ANNS.ChapterIII.Plurisubharmonic.Space.of_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.same_reduced] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.presentation
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.presentation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Triple.any_embedding
    [`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.no_derivative,`ANNS.ChapterIII.Plurisubharmonic.Space.Patch.change] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.TriplePoint.ambient_signs
    [`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.potential_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.TriplePoint.potential_psh
    [`ANNS.ChapterIII.Plurisubharmonic.of_slice_support,`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.trace_ray,`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.uniform_window] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.TriplePoint.uniform_window
    [`generalized_tube_lemma,`ANNS.ChapterIII.Plurisubharmonic.proposition_2_83,`ANNS.ChapterIII.Plurisubharmonic.Strict.StrictAt.perturb,`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.plateau] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.TriplePoint.strict_off
    [`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.immersion,`ANNS.ChapterIII.Plurisubharmonic.Strict.StrictAt.pull,`ANNS.ChapterIII.Plurisubharmonic.Strict.strict_square] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.TriplePoint.immersion
    [`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.branch,`ANNS.ChapterIII.Plurisubharmonic.TriplePoint.quartic_left] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.smooth_reduction_point
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.ph_regular,`ANNS.ChapterIII.Plurisubharmonic.Space.ph_both,`ANNS.ChapterIII.Plurisubharmonic.Mollifier.lemma_2_84] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.Space.ph_in_any
    [`ANNS.ChapterIII.Plurisubharmonic.Space.stable_ph,`ANNS.ChapterIII.Plurisubharmonic.Mollifier.lemma_2_84] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
