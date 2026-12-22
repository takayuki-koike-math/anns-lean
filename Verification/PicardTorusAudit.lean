import ANNS.ChapterIII.PicardTorus
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.proposition_2_138
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_injective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_to_pic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_bijective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.full_integral_lattice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.change_basis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.flat_presentation
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.analytic_add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.analytic_neg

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.proposition_2_138
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_194,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.actual_basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.unitary_class,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.period_torus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_bijective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_to_pic,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.first_betti,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.full_integral_lattice,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.change_basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.compact] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_injective
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheaf_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_to_pic,`ANNS.ChapterIII.UedaEstimate.Cech.kernel] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_to_pic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.picIso_toPic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.sheafI_map,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.turn_square,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.exp_scalar,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Graph.difference] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_bijective
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.atlas_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.real_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.complex_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.realParts,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.class_re_im,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.deRham,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.dol,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.frameConstants,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.sheafComparison] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.full_integral_lattice
    [`ANNS.ChapterIII.UedaEstimate.Cech.bounded_lifts,`ANNS.ChapterIII.UedaEstimate.Cech.parameter_continuous,`ANNS.ChapterIII.UedaEstimate.Cech.class_cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.periodImage_closed,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.lattice_basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.countable_discrete] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.change_basis
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.compatible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.transition,`ANNS.AdditiveCovering.lift_eventually_translation] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.flat_presentation
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.unitary_bundle,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Manifold.c1_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.presentation_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.FlatLines.holomorphic_line_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.analytic_add
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.read_lift] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.analytic_neg
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.read_lift] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
