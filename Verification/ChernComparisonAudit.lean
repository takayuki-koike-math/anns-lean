import ANNS.ChapterIII.ChernComparison
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.locally_exact
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.real_acyclic
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.deRhamTwo
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.cech_deRham_two
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.comparison_independent
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.c1_pull
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.deRhamTwo_natural
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22_natural
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.pull_exact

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.locally_exact
    [`ANNS.ChapterIII.Bidegree.WithFrame.Connection.Radial.real_poincare,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.convex_neighbourhood,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.realSection] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.real_acyclic
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.RealCech.d_primitive,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.cutoffs,`ANNS.ChapterII.OrderedCech.Comparison.global_bijective] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.deRhamTwo
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.real_acyclic,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.locally_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.constant_exact,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.RealComparison.section_kernel] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.cech_deRham_two
    [`ANNS.ChapterII.OrderedCech.Comparison.boundary_lift,`ANNS.ChapterII.OrderedCech.Comparison.boundary_on_sections] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.LogCover.c1_real,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.LogCover.first_lift,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.LogCover.second_lift,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.LogCover.lift_difference,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.LogCover.holomorphic,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.deRhamTwo,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.cech_deRham_two,`ANNS.ChapterII.OrderedCech.Comparison.refine_lift,`ANNS.ChapterII.ExponentialSequence.firstChern_log] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.comparison_independent
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mini_2_21] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.c1_pull
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.pull_gauge,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.pullDisplay_entry,`ANNS.ChapterII.ContinuousAtlas.pull_chern] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.deRhamTwo_natural
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.pullReal_d,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.pullReal_constant,`ANNS.ChapterII.OrderedCech.Comparison.BaseMap.pullSheaf_delta] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22_natural
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.deRhamTwo_natural,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.realC1_pull] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.pull_exact
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22_natural,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dr_equal_iff] [`Oka.AnalyticSheaf.oka_first]
