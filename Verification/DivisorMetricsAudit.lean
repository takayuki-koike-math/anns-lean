import ANNS.ChapterIII.DivisorMetrics
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.formula_195
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.canonical_ratio
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.classD
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.intrinsic_exact
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139_small
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.example_2_140
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.psh_value
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.reference_independent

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.reads_intrinsic,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.intrinsic_exact,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.intrinsic_class,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.logD_integrable] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.formula_195
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.split_current,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.formula_195_parts,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.signed_difference,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.LocalFormula.OnChart.matches] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.canonical_ratio
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.formula_165,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.coefficient_unit] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.classD
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.class_singular,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.exact_add,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.comparison,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.realC1_representative] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.intrinsic_exact
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.currentD_eq,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.signed_equivalent,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.pull_potential,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.pull_dc] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139_small
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.small] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.example_2_140
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.positive,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.reads_singular,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.normalized_off,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.weight_ae] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.psh_value
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.weight_psh] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.reference_independent
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.independent] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
