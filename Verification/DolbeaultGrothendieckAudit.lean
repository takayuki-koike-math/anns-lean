import ANNS.ChapterIII.DolbeaultGrothendieck
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.current_primitive
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smaller_current
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smooth_primitive
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smaller_smooth
#print axioms ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.local_exact
#print axioms ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.eliminate_list
#print axioms ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.elimination
#print axioms ANNS.ChapterIII.LocalDolbeault.distributionComplex
#print axioms ANNS.ChapterIII.LocalDolbeault.smoothComplex
#print axioms ANNS.ChapterIII.LocalDolbeault.Window.current_cancel
#print axioms ANNS.ChapterIII.LocalDolbeault.Window.test_cancel
#print axioms ANNS.ChapterIII.LocalDolbeault.solveOne_partial
#print axioms ANNS.ChapterIII.LocalDolbeault.Window.onTestCLM
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_anti
#print axioms ANNS.ChapterIII.LocalDolbeault.transport_exists
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.send_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionA
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionK
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.primitivesA
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.primitivesK
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.identifies
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.fineK
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.fineA
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.current_kernel_zero
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.embedForm_dbar
#print axioms ANNS.ChapterIII.LocalDolbeault.closed_is_smooth
#print axioms ANNS.ChapterIII.LocalDolbeault.closed_read
#print axioms ANNS.ChapterIII.LocalDolbeault.CR.holomorphic
#print axioms ANNS.ChapterIII.LocalDolbeault.CR.holomorphic_near
#print axioms ANNS.ChapterIII.LocalDolbeault.CR.smooth_near
#print axioms ANNS.ChapterIII.LocalDolbeault.weyl
#print axioms ANNS.ChapterIII.LocalDolbeault.smoothDistr_partial
#print axioms ANNS.ChapterIII.LocalDolbeault.transport_smooth
#print axioms ANNS.ChapterIII.LocalDolbeault.pull_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.glue
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.paste_column
#print axioms ANNS.ChapterIII.LocalDolbeault.Patching.paste_field
#print axioms ANNS.ChapterIII.LocalDolbeault.Patching.paste_exists
#print axioms ANNS.ChapterIII.LocalDolbeault.Patching.paste
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_scaled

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.current_primitive,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.currentDbar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114_smooth
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smooth_primitive,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.current_primitive
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.assembleCurrent_column,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smaller_current,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_cut] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smaller_current
    [`ANNS.ChapterIII.LocalDolbeault.current_local_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.cut_domain_exists] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smooth_primitive
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.assemble_column,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smaller_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transform_cut] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.smaller_smooth
    [`ANNS.ChapterIII.LocalDolbeault.smooth_local_exact] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.local_exact
    [`ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.eliminate_list,`ANNS.ChapterIII.LocalDolbeault.project_positive] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.eliminate_list
    [`ANNS.ChapterIII.LocalDolbeault.window_exists,`ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.elimination,`ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.residual] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.CoordinateComplex.elimination
    [`ANNS.ChapterIII.LocalDolbeault.Eliminates.identity] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.distributionComplex
    [`ANNS.ChapterIII.LocalDolbeault.Window.current_cancel,`ANNS.ChapterIII.LocalDolbeault.Window.current_commute] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.smoothComplex
    [`ANNS.ChapterIII.LocalDolbeault.Window.smooth_cancel,`ANNS.ChapterIII.LocalDolbeault.Window.smooth_commute] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.Window.current_cancel
    [`ANNS.ChapterIII.LocalDolbeault.Window.test_cancel] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.Window.test_cancel
    [`ANNS.ChapterIII.LocalDolbeault.solveOne_partial] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.solveOne_partial
    [`ANNS.ChapterII.CauchyOperator.kernel_dbar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.Window.onTestCLM
    [`ANNS.ChapterIII.LocalDolbeault.solveOne_continuous] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_comp
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_action,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.send_comp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_anti
    [`ANNS.ChapterIII.LocalDolbeault.currentField_commutes,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.pullDistribution_dbar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.transport_exists
    [`ANNS.ChapterIII.Bidegree.formula_125_currents,`ANNS.ChapterIII.Bidegree.pullCurrent_mem,`ANNS.ChapterIII.Bidegree.pullCurrent_action] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.send_comp
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.send_eq,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.send_out,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.coefficient_comp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionA
    [`ANNS.ChapterII.LocalDeRham.Diagram.resolution,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.primitivesA] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.resolutionK
    [`ANNS.ChapterII.LocalDeRham.Diagram.Morphism.resolution,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.primitivesK,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.identifies] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.primitivesA
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114_smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.primitivesK
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.lemma_2_114] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.identifies
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.current_kernel_zero,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.embedForm_injective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.fineK
    [`ANNS.ChapterII.LocalDeRham.Weights.fine,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.weightK] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.fineA
    [`ANNS.ChapterII.LocalDeRham.Weights.fine,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.weightA] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.current_kernel_zero
    [`ANNS.ChapterIII.LocalDolbeault.closed_is_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.asCurrent_transform] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.embedForm_dbar
    [`ANNS.ChapterIII.LocalDolbeault.asCurrent_derivative] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.closed_is_smooth
    [`ANNS.ChapterIII.LocalDolbeault.CR.holomorphic,`ANNS.ChapterIII.LocalDolbeault.closed_read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.closed_read
    [`ANNS.ChapterIII.LocalDolbeault.closed_component] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.CR.holomorphic
    [`ANNS.ChapterIII.LocalDolbeault.CR.holomorphic_near,`ANNS.ChapterIII.LocalDolbeault.Patching.local_ext] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.CR.holomorphic_near
    [`ANNS.ChapterIII.LocalDolbeault.CR.restrict_smooth,`ANNS.ChapterIII.LocalDolbeault.cr_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.CR.smooth_near
    [`ANNS.ChapterIII.LocalDolbeault.CR.laplacian,`ANNS.ChapterIII.LocalDolbeault.weyl,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction.paired_lebesgue] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.weyl
    [`ANNS.EllipticLocal.regular_distribution,`ANNS.ChapterIII.LocalDolbeault.lap_elliptic,`ANNS.ChapterIII.LocalDolbeault.lap_equation] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.smoothDistr_partial
    [`ANNS.ChapterIII.Bidegree.FiberHodge.partial_integral,`ANNS.ChapterIII.Bidegree.partial_byScalar] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.transport_smooth
    [`ANNS.ChapterIII.LocalDolbeault.pull_smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.pull_smooth
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.change_variables,`ANNS.ChapterIII.Bidegree.component_current] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.glue
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.paste_column,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.paste_compatible,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.local_column_ext] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.paste_column
    [`ANNS.ChapterIII.LocalDolbeault.Patching.paste_field,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.window_agrees] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.Patching.paste_field
    [`ANNS.ChapterIII.LocalDolbeault.Patching.paste_exists] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.Patching.paste_exists
    [`ANNS.ChapterIII.LocalDolbeault.Patching.paste_agrees,`ANNS.ChapterIII.LocalDolbeault.Patching.restrict_ext] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.LocalDolbeault.Patching.paste
    [`TestFunction.continuous_iff_continuous_comp,`ANNS.ChapterIII.LocalDolbeault.Patching.paste_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.transformCurrent_scaled
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.send_scaled] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
