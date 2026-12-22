import ANNS.ChapterIII.RungeCurves
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.CurveRunge.proposition_2_179
#print axioms ANNS.ChapterIII.CurveRunge.approximate_sublevel
#print axioms ANNS.ChapterIII.CurveRunge.approximate_global
#print axioms ANNS.ChapterIII.CurveRunge.poles_iff
#print axioms ANNS.ChapterIII.CurveRunge.meromorphic_sequence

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
  checkReferences `ANNS.ChapterIII.CurveRunge.proposition_2_179
    [`ANNS.ChapterIII.CurveRunge.sublevel_sections,`ANNS.ChapterIII.CurveRunge.dense_limit,`ANNS.ChapterIII.CurveRunge.restriction_injective,`ANNS.ChapterIII.CurveRunge.poles_iff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.CurveRunge.approximate_sublevel
    [`ANNS.ChapterIII.CurveRunge.approximate_level,`ANNS.ChapterIII.CurveRunge.approximate_global,`ANNS.ChapterIII.CurveRunge.level_strict,`ANNS.ChapterIII.Ohsawa.log_hessian] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.CurveRunge.approximate_global
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.interpolation_high,`ANNS.ChapterIII.CurveRunge.read_eq,`ANNS.ChapterIII.CurveRunge.approximate_affine,`ANNS.ChapterIII.CurveRunge.entire,`Oka.Cartan.entire_extension_of_germs] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.CurveRunge.poles_iff
    [`ANNS.ChapterIII.CurveRunge.unit_range,`ANNS.ChapterIII.CurveRunge.bounded_multiple,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.product_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.zero_or_unit] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.CurveRunge.meromorphic_sequence
    [`ANNS.ChapterIII.CurveRunge.sublevel_sequence,`ANNS.ChapterIII.CurveRunge.compact_sequence,`ANNS.ChapterIII.CurveRunge.restriction_eq,`ANNS.ChapterIII.CurveRunge.meromorphic_include] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
