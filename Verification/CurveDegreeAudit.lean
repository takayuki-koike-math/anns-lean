import ANNS.ChapterIII.CurveDegree
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_projective
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_196
#print axioms ANNS.ChapterIII.SurfaceDegree.Orientation.degreeEquiv
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.flat_iff_degree
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.distinct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_sheaf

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.c1_surjective,`ANNS.ChapterIII.SurfaceDegree.Orientation.degreeEquiv] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_projective
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_bijective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.degree_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.degree_twist] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.formula_196
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.period_real,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.degree_line,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SurfaceDegree.Orientation.degreeEquiv
    [`ANNS.ChapterIII.SurfaceDegree.Orientation.expansion,`ANNS.ChapterIII.SurfaceDegree.exact_of_faces,`ANNS.ChapterIII.SurfaceDegree.Orientation.joined,`ANNS.ChapterIII.SurfaceDegree.Orientation.annihilates] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.flat_iff_degree
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.unitary_bundle,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.degree_of_unitary,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.change_injective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.distinct
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.two_torsion,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.genus,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.proposition_2_138,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.example_2_127] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_sheaf
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.projective_negative,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.degree_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
