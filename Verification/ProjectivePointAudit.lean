import ANNS.ChapterIII.ProjectivePoint
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.prime_z
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.transition_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.to_dual
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.example_2_66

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.prime_z
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.chart_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Multiplicity.primeZ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.coordinate_pull] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.transition_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.transition_z,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.ratio,`ANNS.ChapterIII.ComplexGeometry.LineDegree.dual_change,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Line.cech_transition] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.to_dual
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.two_frame_iso,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.transition_eq,`ANNS.ChapterII.Ringed.Descent.Framing.remark_3_104_iso_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.example_2_66
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.simple_order,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.weil_point,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.to_dual,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.to_twist,`ANNS.ChapterIII.ComplexGeometry.Tautological.twist_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.zero_weil,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
