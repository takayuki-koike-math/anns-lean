import ANNS.ChapterIII.CompleteKahlerL2
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_107
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_180
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.remark_2_108
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_181
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverse_solution
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.adjoint_of_complete
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_adjoint_of_complete
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chern_adjoint_graph
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.simultaneous_dolbeault
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.simultaneous_hol
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178_joint
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178_bottom
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.small_cutoffs
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.cutoff_joint
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.gradient_B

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_107
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.core_of_complete,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.uniform_of_core,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.estimate_real,`ANNS.ChapterIII.L2Existence.range_bound,`ANNS.ChapterI.mini_6_20_iii] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_180
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_107,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weak_iff,`ANNS.ChapterIII.L2Existence.kernel_bound_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.remark_2_108
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weight_cost,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weighted_of_core,`ANNS.ChapterIII.L2Existence.weighted_cauchy,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.charge_energy] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_181
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.cost_181,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.ingredient_181,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.weight_cost] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverse_solution
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.inverse_cost,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.minimal_solution,`ANNS.ChapterIII.L2Existence.Strict.cauchy,`ANNS.ChapterIII.L2Existence.project_solution] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.adjoint_of_complete
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chern_adjoint,`ANNS.ChapterIII.Friedrichs.Green.adjoint,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.green_D] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_adjoint_of_complete
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chern_adjoint,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.green_D,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.hol_formal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chern_adjoint_graph
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.green_B,`ANNS.ChapterIII.Friedrichs.Green.member,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.gradient_B] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.simultaneous_dolbeault
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chern_joint,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.cutoff_joint,`ANNS.ChapterIII.Friedrichs.Chart.localize,`ANNS.ChapterIII.Friedrichs.vanishing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.simultaneous_hol
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.chern_joint,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.cutoff_joint,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.green_both,`ANNS.ChapterIII.Friedrichs.green_joint] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178_joint
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.simultaneous_dolbeault,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano_fatou,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.fatou_limit,`MeasureTheory.lintegral_liminf_le'] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.formula_178_bottom
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.smooth_approximation,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.nakano_fatou,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.antiDag_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.small_cutoffs
    [`ANNS.ChapterIII.ExtendedCutoff.complete_small_cutoffs,`ANNS.ChapterIII.ExtendedCutoff.compact_near,`ANNS.ChapterIII.ExtendedCutoff.smooth_compact,`ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric.riemannian] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.cutoff_joint
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.local_joint,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.Window.frame_resolves,`ANNS.ChapterIII.Friedrichs.System.identity,`ANNS.ChapterIII.Friedrichs.Factor.commute_avg] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.gradient_B
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.transpose_error,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.ChernPart.comm_bound_sq,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe.real_symbol_estimate,`ANNS.ChapterIII.Bidegree.FiberHodge.symbol_energy,`ANNS.ChapterIII.Bidegree.FiberHodge.dualD_le] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
