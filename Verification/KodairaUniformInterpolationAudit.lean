import ANNS.ChapterIII.KodairaUniformInterpolation
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_positive
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.has_poles
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.PolePatch.uniform_lower
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.power_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.AlongOpen.lift_jet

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_piece,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.from_pieces,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_positive,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_discrete,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.AlongOpen.lift_jet,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.AlongOpen.power,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.pairs_at_power,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.jets_at_power,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_monotone] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_positive
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.has_poles,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.interpolation_of_poles,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.power_curvature,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_pair,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_jet,`ANNS.ChapterIII.ComplexGeometry.Multiplier.log_stalk] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.has_poles
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.PolePatch.weight_integrable,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.PolePatch.limit_ae,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.PolePatch.uniform_lower,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.PolePatch.local_model] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.PolePatch.uniform_lower
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.shell_lower,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.logarithm_levi,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.compact_lower,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.lower_of_eigen] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.power_curvature
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.productMetric_curvature] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.AlongOpen.lift_jet
    [`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.AlongOpen.first_ideal,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.AlongOpen.lift_coefficient] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
