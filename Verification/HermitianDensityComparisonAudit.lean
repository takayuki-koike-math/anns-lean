import ANNS.ChapterIII.HermitianDensityComparison
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_110_norm
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_110
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185_eq
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.formula_185_expansion
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186_eq
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.energy_increases
#print axioms ANNS.ChapterIII.Bidegree.FiberHodge.line_dual
#print axioms ANNS.ChapterIII.ComplexGeometry.HodgeVolume.change_volume
#print axioms ANNS.ChapterIII.ComplexGeometry.HodgeVolume.integral_change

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_110_norm
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.lemma_2_110
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186_eq,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185
    [`ANNS.ChapterIII.Bidegree.FiberHodge.formula_185_array,`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_decrease,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.changeFibre_apply] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_185_eq
    [`ANNS.ChapterIII.Bidegree.FiberHodge.top_det_cancel] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.formula_185_expansion
    [`ANNS.ChapterIII.Bidegree.FiberHodge.diagonal_density,`ANNS.ChapterIII.Bidegree.FiberHodge.density_diagonal_read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186
    [`ANNS.ChapterIII.Bidegree.FiberHodge.inverse_comparison,`ANNS.ChapterIII.Bidegree.FiberHodge.energy_increases,`ANNS.ChapterIII.Bidegree.FiberHodge.variational_bound,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverseA_right] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_186_eq
    [`ANNS.ChapterIII.Bidegree.FiberHodge.inverse_equality,`ANNS.ChapterIII.Bidegree.FiberHodge.line_one_unchanged,`ANNS.ChapterIII.Bidegree.FiberHodge.dual_top] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.energy_increases
    [`ANNS.ChapterIII.Bidegree.FiberHodge.dual_energy,`ANNS.ChapterIII.Bidegree.FiberHodge.slotEnergy_nonneg,`ANNS.ChapterIII.Bidegree.FiberHodge.line_dual] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Bidegree.FiberHodge.line_dual
    [`ANNS.ChapterIII.Bidegree.FiberHodge.eh_lower_top,`ANNS.ChapterIII.Bidegree.FiberHodge.lower_dual,`ANNS.ChapterIII.Bidegree.FiberHodge.reference_adjoint] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HodgeVolume.change_volume
    [`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.volume_existsUnique,`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.patch_density,`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.ratio_factor] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HodgeVolume.integral_change
    [`ANNS.ChapterIII.ComplexGeometry.HodgeVolume.change_volume] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
