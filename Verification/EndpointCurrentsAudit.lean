import ANNS.ChapterIII.EndpointCurrents
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.remark_1_6_current_one
#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.remark_1_6_current_top
#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.semipositive_iff_vectors
#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.oneline_iff
#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.oneline_real
#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.top_real
#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.dirac_iff
#print axioms ANNS.ChapterIII.Bidegree.MeasureCoefficients.PositiveLines.density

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
  checkReferences `ANNS.ChapterIII.Bidegree.MeasureCoefficients.remark_1_6_current_one
    [`ANNS.ChapterIII.Bidegree.MeasureCoefficients.PositiveLines.density,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.MatrixDensity.wedge,`ANNS.ChapterIII.Bidegree.strong_of_psd] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.MeasureCoefficients.remark_1_6_current_top
    [`ANNS.ChapterIII.Bidegree.MeasureCoefficients.common_densities,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.top_recover,`ANNS.ChapterIII.Bidegree.remark_1_6_top] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.MeasureCoefficients.semipositive_iff_vectors
    [`ANNS.ChapterIII.Bidegree.MeasureCoefficients.constant_pull,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.MatrixDensity.quadratic] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.MeasureCoefficients.oneline_iff
    [`ANNS.ChapterIII.Bidegree.MeasureCoefficients.oneline_recover,`ANNS.ChapterIII.Bidegree.nonnegative_iff] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.MeasureCoefficients.dirac_iff
    [`ANNS.ChapterIII.Bidegree.MeasureCoefficients.Represents.change_measure,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.Represents.unique,`MeasureTheory.Measure.rnDeriv_pos] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.MeasureCoefficients.PositiveLines.density
    [`ANNS.ChapterIII.Bidegree.MeasureCoefficients.polar_value,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.all_directions,`ANNS.ChapterIII.Bidegree.MeasureCoefficients.common_densities,`MeasureTheory.Measure.withDensity_rnDeriv_eq] [`Oka.AnalyticSheaf.oka_first]
