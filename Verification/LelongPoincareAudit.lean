import ANNS.ChapterIII.LelongPoincare
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_divisor
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_sources
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_small
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_173
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_matches
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Matches.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.projection_log
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.log_rep
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.rowAction_matrix
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.line_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.slice_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ordinary_slices
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Ordinary.order
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.slices
#print axioms ANNS.ChapterIII.Slicing.area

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.source_of_resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_divisor
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.log_rep,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_matches,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.positive,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.closed,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_sources
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.of_active_sources,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_matches,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_small
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.small,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.of_divisor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_173
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_identity,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_matches,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Matches.unique,`ANNS.ChapterIII.Bidegree.ddc_currents,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ddc_matches
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.projection_log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.rowAction_matrix,`ANNS.ChapterIII.Plurisubharmonic.Representation.ddc_current,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Matches.unique
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.horizontal_exists,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.rowAction_separates,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.projection_separates,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.exists_split_dir,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.polar_value] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.projection_log
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.log_rep,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.fubini,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.line_integral,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.slice_integral,`ANNS.ChapterIII.Plurisubharmonic.Representation.entry_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.log_rep
    [`ANNS.ChapterIII.Plurisubharmonic.Poles.log_psh,`ANNS.ChapterIII.Plurisubharmonic.Psh.local_ball,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.interior_zeros] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.rowAction_matrix
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.projection_minor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.factor_det,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.join_cube,`ANNS.ChapterIII.Bidegree.action_rows,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.constant_wedge,`ANNS.ChapterIII.Positivity.complementary_minor] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.line_integral
    [`ANNS.ChapterIII.Slicing.line_log,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.lap_slice,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.OrdinarySlice.finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.support,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.slice_integral
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ordinary_slices,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Ordinary.order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.IsDivisorIntegral.slices,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.to_line,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ordinary_slices
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.transverse_ae,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.countable_active,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.proper_exceptional,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.admissible,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Ordinary.order
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.radial_transverse,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.in_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.transverse_line] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.slices
    [`ANNS.ChapterIII.Slicing.area,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.horizontal_density,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.current_sum] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Slicing.area
    [`ANNS.ChapterIII.Slicing.ignored,`ANNS.ChapterIII.Slicing.integral_sheet,`ANNS.ChapterIII.Slicing.sheet_fiber] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
