import ANNS.ChapterIII.CurvePositivity
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.theorem_2_177
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.interpolation_high
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.projective_equations
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.positive_iff_integral
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.theorem_2_176_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.lemma_2_178_zero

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.theorem_2_177
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.embedding_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.positive_iff_degree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.interpolation_high,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.degree_of_very_ample,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.theorem_2_136] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.interpolation_high
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.high_degree,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_pair,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.formula_191_jet,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.product_ideal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.projective_equations
    [`ANNS.ChapterIII.ComplexGeometry.Chow.chow,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.linear_system,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.very_ample_high] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.positive_iff_integral
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.positive_iff_degree,`ANNS.ChapterIII.ComplexGeometry.CurveMass.integral_chern] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.theorem_2_176_compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_zero_of_simply_connected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.projective_line_of_genus_zero,`ANNS.ChapterIII.ComplexGeometry.Atlas.ProperEmbedding.biholo_of_dim] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.lemma_2_178_zero
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_zero_iff_compact_cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_zero_of_finite,`ANNS.ChapterIII.ComplexGeometry.Atlas.Lift.finite_pi1,`ANNS.ChapterIII.ComplexGeometry.Atlas.Lift.trivialize,`ANNS.ChapterIII.TwoCharts.simply_connected] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
