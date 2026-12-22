import ANNS.ChapterIII.LelongNumbers
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_102
#print axioms ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.greatest
#print axioms ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.finite
#print axioms ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.attained
#print axioms ANNS.ChapterIII.Plurisubharmonic.LelongNumber.upper
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_chart
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_bounded
#print axioms ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.HasAt.lelong_eq
#print axioms ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.lelong_ddc
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Data.chart_number
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.number_ddc
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.level_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.level_nowhere_dense
#print axioms ANNS.ChapterIII.Plurisubharmonic.LelongNumber.number_order_of_ne
#print axioms ANNS.ChapterIII.Plurisubharmonic.LelongNumber.order_rate
#print axioms ANNS.ChapterIII.Plurisubharmonic.LelongNumber.rate_at_most_order
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.stalk_number
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.principal_number
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Formula.lelong
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.generic_one
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Cusp.singular_example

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_102
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.PshOn.valid_near,`ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_chart,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.greatest] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.greatest
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.nonneg,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.attained,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.finite] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.finite
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Window.ceiling,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.near] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Valid.attained
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Window.sharp,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Window.bound,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.disk_bound,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.strict_disk_bound,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.remove_rate,`ANNS.OneVariable.SubharmonicOn.compare] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.LelongNumber.upper
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.violation,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.varying_center,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Window.move,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.Window.bound] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_chart
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_change,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.invariant,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.coordinate_change,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.log_bound,`DifferentiableAt.isBigO_sub] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_bounded
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.dominated_congr,`ANNS.ChapterIII.ComplexGeometry.Atlas.punctured_coordinates] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.HasAt.lelong_eq
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.HasAt.invariant,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.current_eq,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.continuous_shift] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.lelong_ddc
    [`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.ddc_potential,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.scaled,`ANNS.ChapterIII.Plurisubharmonic.PotentialCurrent.HasPotential.lelong_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Data.chart_number
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Data.lelong_eq,`ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_chart] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.number_ddc
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.ofFunction,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.scaled] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.level_closed
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.number_upper,`ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_upper,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.upper] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.level_nowhere_dense
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.level_closed,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.level_interior,`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.Data.level_pole,`ANNS.ChapterIII.ComplexGeometry.Atlas.lelong_pole,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.pole] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.LelongNumber.number_order_of_ne
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.number_order,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.order_rate,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.rate_at_most_order] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.LelongNumber.order_rate
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.taylor_bound,`ANNS.ChapterIII.VanishingOrder.mem_iff_series,`HasFPowerSeriesAt.isBigO_sub_partialSum_pow] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.Plurisubharmonic.LelongNumber.rate_at_most_order
    [`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.direction_lower,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.direction_factor,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.nonzero_direction,`ANNS.ChapterIII.VanishingOrder.initial_nonzero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.stalk_number
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.germ_in_chart,`ANNS.ChapterIII.Plurisubharmonic.LelongNumber.number_order,`Oka.germAt] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.principal_number
    [`ANNS.ChapterIII.ComplexGeometry.Atlas.Potential.number_ddc,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.section_number] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Formula.lelong
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Formula.local_potential,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_173,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.section_number,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.generic_one
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.regular_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.reduced_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.smooth_order] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Cusp.singular_example
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Cusp.singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Cusp.cusp_number,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.principal_number,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.order_origin,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.order_curve,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
