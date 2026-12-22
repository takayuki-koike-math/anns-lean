import ANNS.ChapterIII.HolomorphicDiskCriterion
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.theorem_2_88
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disks_at_singular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_necessary
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_equiv
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_test_reduction
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.open_push
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_criterion_smooth_reduction
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disks_at_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.theorem_2_88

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.theorem_2_88
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_necessary,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.reduction_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_test_reduction,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disks_reduced,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disks_at_singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disks_at_singular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.open_push,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.DiskTest.comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.reduced_open] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_necessary
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.pull_psh,`ANNS.ChapterIII.ComplexGeometry.Atlas.disk_subharmonic,`ANNS.ChapterIII.ComplexGeometry.Atlas.space_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_equiv
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.descend,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.descend_comp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_test_reduction
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_factor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.universal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.open_push
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.image_chart,`ANNS.ChapterIII.Plurisubharmonic.Space.reverse_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.same_reduced] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_criterion_smooth_reduction
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_criterion_manifold,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_test_reduction] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disks_at_smooth
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.psh_of_disks,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.open_push,`ANNS.ChapterIII.ComplexGeometry.Atlas.space_psh] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.theorem_2_88
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.disk_necessary,`ANNS.ChapterIII.ComplexGeometry.Atlas.disk_morphism,`ANNS.ChapterIII.Plurisubharmonic.psh_of_disk_tests,`ANNS.ChapterIII.Plurisubharmonic.Slice.small_mean] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
