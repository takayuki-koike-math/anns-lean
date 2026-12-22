import ANNS.ChapterIII.CompactDivisorPairing
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.lemma_2_146_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_200
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.Adapted.independent
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.Adapted.to_realC1
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_201_base
#print axioms ANNS.ChapterIII.ComplexGeometry.ChernProduct.divisor_symmetry
#print axioms ANNS.ChapterIII.ComplexGeometry.ChernProduct.Trace.tensor_slot
#print axioms ANNS.ChapterIII.ComplexGeometry.ChernProduct.formula_204
#print axioms ANNS.ChapterIII.ComplexGeometry.ChernProduct.formula_203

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.lemma_2_146_integral
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.adapted_exists,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_200,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_201,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.Adapted.curvature_support,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.flat_off,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.section_good] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_200
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.intrinsic_exact,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.currentD_exact,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact.primitive_support,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.Adapted.log_compact] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.Adapted.independent
    [`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Compact.primitive_smooth,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.Adapted.ratio_compact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.exact_difference] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.Adapted.to_realC1
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_201_base
    [`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing.pair_congr,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing.stokes,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing.Weights.by_parts,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing.Weights.assemble,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing.action_d,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing.pair_integral,`ANNS.ChapterIII.ComplexGeometry.CurrentDR.Pairing.smooth_integral,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.integral_chart] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ChernProduct.divisor_symmetry
    [`ANNS.ChapterIII.ComplexGeometry.ChernProduct.divisor_value,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.symmetric,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_201_base] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ChernProduct.Trace.tensor_slot
    [`ANNS.ChapterIII.ComplexGeometry.ChernProduct.cl_tensor,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.cl_picard,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Manifold.c1_eq,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.Trace.evalTwo_exact,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.wedge_closed_right] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ChernProduct.formula_204
    [`ANNS.ChapterIII.ComplexGeometry.ChernProduct.integral_common,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.product_closed,`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.formula_201_base] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.ChernProduct.formula_203
    [`ANNS.ChapterIII.ComplexGeometry.ChernProduct.product_perm,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.product_swap,`ANNS.ChapterIII.ComplexGeometry.ChernProduct.wedge_commute] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
