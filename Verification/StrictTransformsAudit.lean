import ANNS.ChapterIII.StrictTransforms
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_reduced
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_coeff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.admissible_push
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.push_total
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.decomposition
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_comp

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_reduced
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.closure_complement,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.canonical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.locally_finite,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_coeff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.transform_compare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.over_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.strict_component,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.admissible_push
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.on_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_image,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.proper,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.push_total
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_coeff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.admissible_push,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.decomposition
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_else,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_nonexceptional,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_comp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.lift_comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.strict_else,`Oka.Stein.IsStein.cartan] [`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
