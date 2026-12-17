import ANNS.ChapterIII.SeparateAnalyticity
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.theorem_1_18
#print axioms ANNS.ChapterIII.theorem_1_18_continuous
#print axioms ANNS.ChapterIII.remark_1_19
#print axioms ANNS.ChapterIII.Hartogs.Separate.analytic
#print axioms ANNS.ChapterIII.Hartogs.mini_exercise_1_21
#print axioms ANNS.ChapterIII.Hartogs.formula_111
#print axioms ANNS.ChapterIII.PowerSeries.remark_1_23_separate
#print axioms ANNS.ChapterIII.PowerSeries.formula_112
#print axioms ANNS.ChapterIII.theorem_1_41_separate
#print axioms ANNS.ChapterIII.theorem_1_41_weak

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
  checkReferences `ANNS.ChapterIII.Hartogs.Separate.analytic
    [`Oka.Grauert.Cut.taylor_sum,`Oka.Grauert.Cut.taylor_bound,`ANNS.OneVariable.mini_exercise_9_7_ii,`ANNS.ChapterIII.Hartogs.mini_exercise_1_21,`Oka.Preparation.holomorphic_locally_uniform_limit_fderiv] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.theorem_1_18
    [`ANNS.LocalWeakWirtinger.theorem_I_8_37,`ANNS.ChapterIII.Hartogs.Separate.analytic,`ANNS.ChapterIII.PowerSeries.sumTo_blocks,`ANNS.ChapterIII.CauchyRiemann.weak_classical,`differentiableAt_complex_iff_differentiableAt_real] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.PowerSeries.formula_112
    [`Oka.Cauchy.Families.lift,`Oka.Cauchy.circleFunctional_eq,`ANNS.ChapterIII.PowerSeries.isolate_bound,`ANNS.ChapterIII.PowerSeries.summable_geometric_multi] []
  checkReferences `ANNS.ChapterIII.theorem_1_41_weak
    [`ANNS.ChapterIII.remark_1_19,`ANNS.ChapterIII.theorem_1_41_separate,`ANNS.ChapterIII.theorem_1_41_functions,`Oka.AnalyticSheaf.oka_first,`ANNS.LocalWeakWirtinger.theorem_I_8_37] []
