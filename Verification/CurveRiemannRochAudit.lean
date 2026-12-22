import ANNS.ChapterIII.CurveRiemannRoch
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.increments
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.onto_divisors
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.point_sum
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_197_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_197_projective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_i
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_ii
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_iii
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.formula_219
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_iv
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.riemann_roch_curvature
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.high_degree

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.increments
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.Fiber.jump,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.point_surj] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.onto_divisors
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.Section.effective_class,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.increments] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.point_sum
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.exact_count,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.mass_sum] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_197_curvature
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_196,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.exact_count] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_197_projective
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_point,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.divisor_value] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_i
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.hZero_canonical,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_127] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_ii
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.one_pole,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.sigma_ne,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.Section.effective_class] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_iii
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.point_sequence,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.Fiber.quotient_size,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.increments] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.formula_219
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.canonical_degree,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.genus_eq] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_iv
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.formula_220,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.dual_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.twist_class] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.riemann_roch_curvature
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_196,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.formula_220] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.high_degree
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.negative,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.canonical_degree] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
