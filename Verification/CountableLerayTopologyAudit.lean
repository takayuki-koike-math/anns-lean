import ANNS.ChapterIII.CountableLerayTopology
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.remark_2_161
#print axioms ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.omega
#print axioms ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.toDolbeault_class
#print axioms ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.not_finite_of_nonhausdorff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech.formula_218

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.remark_2_161
    [`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.zero,`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.positive,`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.ladder_compare,`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.topology_of_lifts,`ANNS.ChapterIII.CechLadder.lift_descent,`ANNS.ChapterIII.CechLadder.simultaneous,`ANNS.ChapterIII.SectionTopology.Cech.topology_of_relation,`ANNS.ChapterII.LocalDeRham.Diagram.ordinary_steps,`ANNS.ChapterII.CechSign.remark_A_1_5] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.omega
    [`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.remark_2_161,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaEncoding] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.toDolbeault_class
    [`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.comparison_class,`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.derivedHomeo] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.not_finite_of_nonhausdorff
    [`ANNS.ChapterIII.ComplexGeometry.DolbeaultTopology.hausdorff_iff,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.FormTopology.Cover.finite_hausdorff] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech.formula_218
    [`ANNS.ChapterIII.SectionTopology.Cech.quotient_218,`ANNS.ChapterIII.SectionTopology.Cech.independent,`ANNS.ChapterIII.SectionTopology.Cech.common_stein,`ANNS.ChapterIII.SectionTopology.Cech.refineEquiv,`ANNS.ChapterIII.SectionTopology.Cech.quotient_inverse,`ANNS.ChapterII.OrderedCech.Comparison.leray_bijective] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
