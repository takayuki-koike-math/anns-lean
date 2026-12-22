import ANNS.ChapterIII.KodairaInterpolation
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.jet_of_poles
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.pair_of_poles
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.adjointIso
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate_germs
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate_residues
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.chart_radial
#print axioms ANNS.ChapterIII.ComplexGeometry.Multiplier.Near.of_model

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.jet_of_poles
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_jet,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate_germs,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.nadel_one,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_monotone,`ANNS.ChapterIII.ComplexGeometry.Multiplier.log_stalk,`ANNS.ChapterIII.ComplexGeometry.Multiplier.chart_formula_190,`ANNS.ChapterIII.ComplexGeometry.Multiplier.radial] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.pair_of_poles
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_pair,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate_values,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.nadel_one] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.adjointIso
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.cancellation,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.dual_class,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.tensor_class] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate_germs
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.coordinate_congr,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.ideal_on_tensor,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.lift_of_one,`ANNS.ChapterII.Underlying.kernel_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate_residues
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolate_germs] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.chart_radial
    [`ANNS.ChapterIII.ComplexGeometry.Multiplier.near_parameter,`ANNS.ChapterIII.ComplexGeometry.Multiplier.centered_power,`ANNS.ChapterIII.ComplexGeometry.Multiplier.radial] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Multiplier.Near.of_model
    [] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
