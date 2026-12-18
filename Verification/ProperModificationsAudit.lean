import ANNS.ChapterIII.ProperModifications
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.blowdown_over
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.off
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.FiniteModification.comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.all_divisors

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.blowdown_over
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.point_away,`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.proper,`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.dense] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.off
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.compare_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Away.test] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.FiniteModification.comp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.comp_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.dense_preimage,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.image_complement] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.all_divisors
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Away.stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.full_of_dense] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
