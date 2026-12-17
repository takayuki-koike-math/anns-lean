import ANNS.ChapterIII.PositiveForms
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexTangent.remark_1_1
#print axioms ANNS.ChapterIII.FormConjugation.mini_exercise_1_2
#print axioms ANNS.ChapterIII.Bidegree.formula_93
#print axioms ANNS.ChapterIII.Bidegree.total_decomposition
#print axioms ANNS.ChapterIII.Bidegree.forms_independent
#print axioms ANNS.ChapterIII.Bidegree.formula_94_real
#print axioms ANNS.ChapterIII.Bidegree.realize11_apply
#print axioms ANNS.ChapterIII.OneOne.mini_exercise_1_4
#print axioms ANNS.ChapterIII.Bidegree.definition_1_5_regular
#print axioms ANNS.ChapterIII.Bidegree.remark_1_6_one
#print axioms ANNS.ChapterIII.Bidegree.remark_1_6_top
#print axioms ANNS.ChapterIII.Bidegree.lemma_1_7_coordinates
#print axioms ANNS.ChapterIII.Bidegree.lemma_1_7_iii
#print axioms ANNS.ChapterIII.NormalCoordinates.formula_96
#print axioms ANNS.ChapterIII.NormalCoordinates.lemma_1_9_pullback
#print axioms ANNS.ChapterIII.Bidegree.mini_exercise_1_10
#print axioms ANNS.ChapterIII.NormalCoordinates.remark_1_25
#print axioms ANNS.ChapterIII.Bidegree.remark_1_25_volume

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
  checkReferences `ANNS.ChapterIII.Bidegree.formula_93
    [`ANNS.ChapterIII.Bidegree.monomial_basis,`exteriorPower.ιMulti_family_span_fixedDegree_of_span] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.lemma_1_7_coordinates
    [`ANNS.ChapterIII.Bidegree.pull_volume,`ANNS.ChapterIII.Positivity.complementary_minor,`ANNS.ChapterIII.Bidegree.test_coefficient] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.definition_1_5_regular
    [`ANNS.ChapterIII.Bidegree.regularWedge,`ANNS.ChapterIII.Bidegree.measure_of_nonneg,`ANNS.ChapterIII.Bidegree.recover_component] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.NormalCoordinates.lemma_1_9_pullback
    [`ANNS.ChapterIII.NormalCoordinates.closed_iff_symmetric,`ANNS.ChapterIII.NormalCoordinates.form_pull,`ANNS.ChapterIII.NormalCoordinates.correction_normal] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.mini_exercise_1_10
    [`ANNS.Distribution.extend,`ANNS.ChapterIII.Bidegree.direction_comm,`ExteriorAlgebra.ι_add_mul_swap] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.remark_1_25_volume
    [`ANNS.ChapterIII.Bidegree.omega_power,`ANNS.ChapterIII.OneOne.gram_det,`ANNS.ChapterIII.Bidegree.area] [`Oka.AnalyticSheaf.oka_first]
