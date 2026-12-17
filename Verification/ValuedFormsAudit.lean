import ANNS.ChapterIII.ValuedForms
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.mini_exercise_2_17_i
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.Exponential.mini_exercise_2_17_ii
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.Exponential.not_natural
#print axioms ANNS.ChapterIII.Bidegree.WithFrame.flat_transform
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.formula_145
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.dbar_coord
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.zero_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dolbeault_square
#print axioms ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.holomorphicKernel
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.omegaKernelIso_ι
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.omegaSections_restrict
#print axioms ANNS.ChapterIII.ComplexGeometry.Tangent.omega_exact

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.mini_exercise_2_17_i
    [`ANNS.ChapterIII.Bidegree.WithFrame.formula_145_frame,`ANNS.ChapterIII.Bidegree.Substitution.formula_125,`ANNS.ChapterIII.Bidegree.mini_exercise_1_10] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.WithFrame.Exponential.mini_exercise_2_17_ii
    [`ANNS.ChapterIII.Bidegree.WithFrame.Exponential.dz_ne,`ANNS.ChapterIII.Bidegree.WithFrame.Exponential.d_value] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.WithFrame.Exponential.not_natural
    [`ANNS.ChapterIII.Bidegree.WithFrame.Exponential.mini_exercise_2_17_ii,`ANNS.ChapterIII.Bidegree.WithFrame.Exponential.matrix_hol] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Bidegree.WithFrame.flat_transform
    [`ANNS.ChapterIII.Bidegree.WithFrame.exterior_transform,`ANNS.ChapterIII.Bidegree.WithFrame.flat_zero] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.dbar_coord
    [`ANNS.ChapterIII.Bidegree.WithFrame.coordinate_formula] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.zero_iff
    [`ANNS.ChapterIII.Bidegree.WithFrame.zero_iff_coeff,`ANNS.ChapterIII.Hartogs.separate_iff_analytic] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dolbeault_square
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.glue,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.dbar_square,`ANNS.ChapterII.definition_3_50_gluing] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.holomorphicKernel
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Encoding.isKernel,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.functionEncoding] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.omegaKernelIso_ι
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Encoding.isKernel,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaEncoding,`ANNS.ChapterIII.ComplexGeometry.Tangent.cotangent_change,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Display.extract_good,`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.good_point,`ANNS.ChapterIII.Hartogs.separate_iff_analytic] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Tangent.omegaSections_restrict
    [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Encoding.sections_restrict,`ANNS.ChapterIII.ComplexGeometry.Tangent.omegaEncoding] [`Oka.AnalyticSheaf.oka_first]
