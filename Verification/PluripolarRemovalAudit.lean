import ANNS.ChapterIII.PluripolarRemoval
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.envelope_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.fill_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.recover
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94_pluriharmonic
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.removable_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.continuous_psh
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.removable_pluriharmonic_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Crossing.counterexample_2_94
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Crossing.no_germ
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.remark_2_95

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.psh_extension,`ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.determines,`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.envelope_eq,`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.extension_reg] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.envelope_eq
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.envelope_off,`ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_86,`ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.unique_coords,`ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.integrable_coords] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.fill_psh
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.psh_of_finite,`ANNS.ChapterIII.Plurisubharmonic.of_slice_support] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.recover
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.small_scalars,`ANNS.ChapterIII.Plurisubharmonic.Envelope.least] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94_pluriharmonic
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.extend_real,`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94,`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_84,`ANNS.ChapterIII.ComplexGeometry.Atlas.pluri_parts] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.removable_iff
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94,`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.bound_at] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.continuous_psh
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Removal.psh_extension,`ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.dense_compl] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.removable_pluriharmonic_iff
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94_pluriharmonic] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Crossing.counterexample_2_94
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Crossing.no_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.line_le] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.Crossing.no_germ
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90_germ,`ANNS.ChapterIII.Plurisubharmonic.Space.PshAt.upper] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.remark_2_95
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94_pluriharmonic,`ANNS.ChapterIII.ComplexGeometry.Atlas.binary_constant,`ANNS.ChapterIII.ComplexGeometry.Atlas.Pluripolar.dense_compl] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
