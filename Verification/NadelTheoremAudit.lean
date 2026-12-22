import ANNS.ChapterIII.NadelTheorem
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_monotone
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.kernelIso
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.local_exact
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.kernel_vanishing
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_top
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.global_exact
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.solve_local_mass
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_iff_framed
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.twist_ideal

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.vanishing,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaEncoding,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.kernelIso,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.kernel_vanishing,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.local_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_lift,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_contract,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.global_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterI.mini_exercise_4_11_i] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_smooth
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularization_if_smooth,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.regularizes_constant] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_monotone
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135,`ANNS.ChapterIII.ComplexGeometry.Multiplier.lower_of_monotone] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.kernelIso
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.augment_bijective,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.hol_onto,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.readBasis,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.hol_framed,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.lift_in_basis,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.current_kernel_zero,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.lift_mono,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.local_induction,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.multiply_injective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.local_exact
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.small_solvable,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.solve_chart,`ANNS.ChapterIII.ComplexGeometry.Multiplier.from_chart_lower,`ANNS.ChapterIII.ComplexGeometry.Multiplier.euclidean_kahler,`ANNS.ChapterIII.ComplexGeometry.Multiplier.coordinate_exhaustion,`ANNS.ChapterIII.Plurisubharmonic.Representation.smaller_ball,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.global_exact] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_smooth
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.field_product,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_iff_framed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.kernel_vanishing
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.local_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.comparisonH,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_global,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.resolution,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_glues,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_smooth] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_top
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.paste_fields,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.mass_paste,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.describes_unique] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.global_exact
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.solve_current,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.closed_iff_current,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_top,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.solve_local_mass] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.solve_local_mass
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_pair,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.damp_regularizes,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.twist_lower,`ANNS.ChapterIII.ComplexGeometry.Multiplier.Growth.both,`ANNS.ChapterI.mini_exercise_4_11_i] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_iff
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.current_graph,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.graph_current,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.local_dual] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weighted_iff_framed
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.frame_of_represents,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.weight_near_of_framed] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.Nadel.twist_ideal
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.shift_continuous,`ANNS.ChapterIII.ComplexGeometry.Multiplier.at_germ] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
