import ANNS.ChapterIII.UnitaryHodgeTheory
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.total_formal
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_188
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.sumEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.harmonicSum
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.total_kernel
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.conjugate_twice
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.conjugateDual
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.conjugateScalar
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.proposition_2_124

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.total_formal
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_formal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_formal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_188
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.flat_boxes,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_antiDag,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.anti_holDag,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.IsUnitaryFlat.wedge_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.sumEquiv
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.transform_part,`ANNS.ChapterIII.Bidegree.pick_sum] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.harmonicSum
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_188,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.assemble_decompose] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.total_kernel
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.total_formal,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.kernel_energy] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.conjugate_twice
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.simultaneous,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.conjugate_at] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.conjugateDual
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.conjugateHarmonic,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.ConjugateAt.box,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.IsUnitaryFlat.dual] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.conjugateScalar
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.conjugateHarmonic,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.IsUnitaryFlat.scalarPartners] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.proposition_2_124
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_188,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.harmonicSum,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.conjugateDual,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.conjugateScalar,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.finite_harmonic,`Oka.Stein.IsStein.cartan,`Oka.Stein.domain_theoremB] [`Oka.Stein.Thickening.cartan,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
