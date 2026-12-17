import ANNS.ChapterIII.LeviForms
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Levi.remark_1_11
#print axioms ANNS.ChapterIII.Levi.ddc_harmonic
#print axioms ANNS.ChapterIII.Defining.mini_exercise_1_12_i
#print axioms ANNS.ChapterIII.Hypersurface.mini_exercise_1_12_ii
#print axioms ANNS.ChapterIII.Hypersurface.mini_exercise_1_12_iii
#print axioms ANNS.ChapterIII.Hypersurface.mini_exercise_1_12_iv
#print axioms ANNS.ChapterIII.Hypersurface.oriented_inertia
#print axioms ANNS.ChapterIII.Hypersurface.remark_1_13_reverse
#print axioms ANNS.ChapterIII.Hypersurface.lemma_1_14
#print axioms ANNS.ChapterIII.Hypersurface.remark_1_15
#print axioms ANNS.ChapterIII.Bidegree.dc_evaluate
#print axioms ANNS.ChapterIII.Bidegree.ddc_extDeriv
#print axioms ANNS.ChapterIII.Cartesian.mini_exercise_1_16_ii
#print axioms ANNS.ChapterIII.Hypersurface.mini_exercise_1_16_iii
#print axioms ANNS.ChapterIII.Hypersurface.mini_exercise_1_16_iv
#print axioms ANNS.ChapterIII.Hypersurface.flat_iff_involutive_on
#print axioms ANNS.ChapterIII.Hypersurface.flat_C2
#print axioms ANNS.ChapterIII.Hypersurface.remark_1_17
#print axioms ANNS.ChapterIII.Hypersurface.integral_leaf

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
  checkReferences `ANNS.ChapterIII.Levi.remark_1_11
    [`ANNS.WirtingerSobolev.realBasis,`ANNS.ChapterIII.Levi.formula_36] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Hypersurface.oriented_inertia
    [`ANNS.ChapterIII.Levi.formula_393,`ANNS.ChapterIII.Defining.positive_factor,`ANNS.ChapterIII.Defining.quotient_identity,`ANNS.ChapterIII.Hypersurface.charpoly_frame] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Hypersurface.lemma_1_14
    [`ANNS.ChapterIII.Hypersurface.prescribed_frame,`ANNS.ChapterIII.Hypersurface.Adapted.Q_real,`ANNS.ChapterIII.NormalCoordinates.analytic_polynomial_chart,`ANNS.ChapterIII.Jet.implicit_graph,`ANNS.ChapterIII.Jet.quadratic_remainder,`ANNS.ChapterIII.Jet.cubic_remainder] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Hypersurface.remark_1_15
    [`ANNS.ChapterIII.Hypersurface.lemma_1_14,`ANNS.ChapterIII.Hypersurface.unitary_one] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.ddc_extDeriv
    [`extDeriv_apply_vectorField,`ANNS.ChapterIII.Bidegree.iddbar_form] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Hypersurface.flat_iff_involutive_on
    [`extDeriv_apply_vectorField,`ANNS.ChapterIII.Hypersurface.horizontal_extension,`ANNS.ChapterIII.Defining.tangent_deriv_zero,`ANNS.ChapterIII.Hypersurface.flat_iff_ddc,`ANNS.ChapterIII.Hypersurface.remark_1_13] [`Oka.AnalyticSheaf.oka_first]
