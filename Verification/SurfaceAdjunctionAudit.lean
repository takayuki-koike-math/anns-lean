import ANNS.ChapterIII.SurfaceAdjunction
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.example_2_145
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.defining_simple
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.exercise_3_i_closed
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.genus_formula
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.project_holomorphic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.exact_fibers
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.real_normal_iso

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.example_2_145
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.pair_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.normal_restriction,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.immersion_stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.defining_simple] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.defining_simple
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.regular_parameter,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.curve_equation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.ideal_weight,`ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.tangent_germ] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.exercise_3_i_closed
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.exercise_3_i,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.curve_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.adjunction_class,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.correction_change] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.genus_formula
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.adjunction_pic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.canonical_degree] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.project_holomorphic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.ontoLine_holomorphic] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.exact_fibers
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.inclusion_injective,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.kernel] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.real_normal_iso
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.toComplex_derivative,`ANNS.NormalTube.tangentImage] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
