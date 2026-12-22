import ANNS.ChapterIII.RiemannMapping
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Uniformization.riemann_mapping_at
#print axioms ANNS.ChapterIII.Uniformization.Pole.classify
#print axioms ANNS.ChapterIII.Uniformization.Pole.two_sheets
#print axioms ANNS.ChapterIII.Uniformization.Surface.project
#print axioms ANNS.ChapterIII.Uniformization.Surface.closed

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
  checkReferences `ANNS.ChapterIII.Uniformization.riemann_mapping_at
    [`ANNS.ChapterIII.Uniformization.start,`ANNS.ChapterIII.Uniformization.maximal_onto,`ANNS.ChapterIII.Uniformization.extremal,`ANNS.ChapterIII.Uniformization.montel,`ANNS.ChapterIII.Uniformization.strict_schwarz,`ANNS.ChapterIII.Uniformization.injective_limit,`ANNS.ChapterIII.Uniformization.analytic_inverse] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.OpenUniformization]
  checkReferences `ANNS.ChapterIII.Uniformization.Pole.classify
    [`ANNS.ChapterIII.Uniformization.Pole.omit_value,`ANNS.ChapterIII.Uniformization.Pole.shifted_regular,`ANNS.ChapterIII.Uniformization.plane_or_disk,`ANNS.ChapterIII.Uniformization.riemann_mapping] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.OpenUniformization]
  checkReferences `ANNS.ChapterIII.Uniformization.Pole.two_sheets
    [`ANNS.ChapterIII.Uniformization.Pole.sheet,`ANNS.ChapterIII.Uniformization.Pole.ordinary,`ANNS.ChapterIII.Uniformization.Pole.varies_at] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.OpenUniformization]
  checkReferences `ANNS.ChapterIII.Uniformization.Surface.project
    [`ANNS.ChapterIII.Uniformization.Surface.tests,`ANNS.ChapterIII.Uniformization.Surface.integral_inner,`Submodule.sub_starProjection_mem_orthogonal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.OpenUniformization]
  checkReferences `ANNS.ChapterIII.Uniformization.Surface.closed
    [`ANNS.ChapterIII.Uniformization.Surface.stokes,`ANNS.ChapterIII.Uniformization.Surface.chart_curl,`ANNS.ChapterIII.Uniformization.Planar.mixed,`ANNS.ChapterIII.Uniformization.Surface.localize,`ANNS.ChapterIII.Uniformization.Surface.transform] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.OpenUniformization]
