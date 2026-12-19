import ANNS.ChapterIII.OneOnePotentials
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_118_general_real
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.lemma_2_118_general_real
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_118_real
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.lemma_2_118_real
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.local_real
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.local_real
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.local_psh
#print axioms ANNS.ChapterIII.LocalDolbeault.Regularization.difference_smooth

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_118_general_real
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.FirstVanishing.solve_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.FirstVanishing.glue,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.RealComparison.section_kernel,`ANNS.ChapterIII.LocalDolbeault.split_exact,`ANNS.ChapterIII.LocalDolbeault.Potentials.real_potential] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.lemma_2_118_general_real
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.FirstVanishing.solve_current,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.FirstVanishing.glue,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.current_kernel_zero,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.RealComparison.section_kernel,`ANNS.ChapterIII.LocalDolbeault.split_exact,`ANNS.ChapterIII.LocalDolbeault.Potentials.real_potential] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_118_real
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.solve_form,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.additiveComparison] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.lemma_2_118_real
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.solve_distribution,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.toCurrents] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.local_real
    [`ANNS.ChapterIII.LocalDolbeault.Potentials.lemma_2_118_smooth,`ANNS.ChapterIII.LocalDolbeault.Potentials.primitive_smooth,`ANNS.ChapterIII.LocalDolbeault.smooth_local_exact,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial.primitive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.local_real
    [`ANNS.ChapterIII.LocalDolbeault.Potentials.lemma_2_118_current,`ANNS.ChapterIII.LocalDolbeault.Potentials.primitive_current,`ANNS.ChapterIII.LocalDolbeault.current_local_exact,`ANNS.ChapterIII.LocalDolbeault.closed_is_smooth,`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial.primitive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Distribution.local_psh
    [`ANNS.ChapterIII.LocalDolbeault.Regularization.lemma_2_118_psh,`ANNS.ChapterIII.LocalDolbeault.Regularization.as_psh,`ANNS.ChapterIII.LocalDolbeault.Regularization.compare_radius,`ANNS.ChapterIII.LocalDolbeault.Regularization.trace_smear,`ANNS.ChapterIII.LocalDolbeault.Regularization.pettis,`ANNS.ChapterIII.LocalDolbeault.Regularization.integral_interchange,`ANNS.ChapterIII.LocalDolbeault.Regularization.antitone_limit,`ANNS.ChapterIII.LocalDolbeault.Regularization.Matches.regular,`ANNS.ChapterIII.Plurisubharmonic.Representation.weak_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.Regularization.difference_smooth
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
