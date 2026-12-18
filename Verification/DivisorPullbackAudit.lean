import ANNS.ChapterIII.DivisorPullback
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.definition_2_70
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.iff_presented
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.effective_criterion
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.IsPull.ideal_eq
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.canonical_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.own_support
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.axis_example
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.full_of_dense
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.total_comp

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.definition_2_70
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Carries.unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.fraction_compare,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.presentation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.represent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.regular_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.carries_pair] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.iff_presented
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.presentation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.represent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.carries_read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.effective_criterion
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.CanPull.regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Carries.regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.germ_read] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.IsPull.ideal_eq
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.IsPull.ideal_map,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.ideal_equation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.extended_stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.read_mem] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.canonical_pull
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.lineIso,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.Patch.matching,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.IsPull.change,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.cross,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.cross_unique,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.Eqn.ratio,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.FrameMatching.formula,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.old_value,`ANNS.ChapterII.Ringed.FramePullback.triv_coord,`ANNS.ChapterII.Ringed.FramePullback.change,`ANNS.ChapterII.Ringed.Descent.LocalMap.iso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.own_support
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.pull_zero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.equation_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.inverse_rank,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.cannot_pull_through,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.vanishes_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.cannot_pull_zero] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.axis_example
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.cannot_pull_zero,`ANNS.ChapterIII.ComplexGeometry.Node.axis_ideal,`ANNS.ChapterIII.ComplexGeometry.PlaneCusp.axis_regular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.full_of_dense
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.not_zero_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Fractions.extends_coherent] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.total_comp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.Full.comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.IsPull.comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Carries.comp,`ANNS.ChapterII.Ringed.LocRingSpC.comp_stalk] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
