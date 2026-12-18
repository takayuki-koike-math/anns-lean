import ANNS.ChapterIII.Desingularization
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.modification
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.locally_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.finite_desingularization
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_through
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.conditions_after
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72_compact
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_space
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_unit_iff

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.modification
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.initial_over,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Modification.Over.comp] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.locally_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.stable,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.iso_on] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.modification,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.locally_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.dense_outside,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_52] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.finite_desingularization
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Tower.compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Steps.over] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_through
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_support,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_of_steps] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.conditions_after
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_coherent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.nonzero_of_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.extend_support] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72_compact
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.singular_coherent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.refine_compact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_support,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.conditions_after,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_through] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_space
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.singular_coherent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.compact_resolution,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_through] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_smooth
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.smooth_singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.unit_log] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.resolve_unit_iff
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.singular_support,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.smooth_singular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
