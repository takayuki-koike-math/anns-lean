import ANNS.ChapterIII.RealAnalyticTools
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_56
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.compact_homology
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_pair
#print axioms ANNS.ChapterIII.Gradient.theorem_2_57
#print axioms ANNS.ChapterIII.Gradient.real_line
#print axioms ANNS.ChapterIII.Gradient.noncritical
#print axioms ANNS.ChapterIII.Gradient.holomorphic_squares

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RealTriangulation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ambient_triangulation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Underlying.real_zero,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Underlying.forget,`ANNS.ChapterIII.ComplexGeometry.RealEquation.analytic_single,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.image_analytic,`ANNS.ChapterIII.Triangulations.compatible,`ANNS.ChapterIII.Triangulations.induced,`ANNS.ChapterIII.Triangulations.nested,`ANNS.ChapterIII.Triangulations.finite_selected] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_56
    [`ANNS.ChapterIII.FiniteHomology.triangulated,`ANNS.ChapterIII.FiniteHomology.two_sets,`ANNS.MayerVietoris.shortExact,`ANNS.MayerVietoris.unionIso,`ANNS.ChapterII.Transition.FlatClass.Extension.example_3_117_cofinal] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.RealTriangulation]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.compact_homology
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ambient_triangulation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_56] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_pair
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_56] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Gradient.theorem_2_57
    [`ANNS.ChapterIII.Gradient.PrincipalResolution,`ANNS.ChapterIII.Gradient.descend,`ANNS.ChapterIII.Gradient.projected,`ANNS.ChapterIII.Gradient.compact_control,`ANNS.ChapterIII.Gradient.Monomial.slope_bound,`ANNS.ChapterIII.Gradient.Monomial.direction,`ANNS.ChapterIII.Gradient.Monomial.min_coord,`ANNS.ChapterIII.Gradient.real_slice,`ANNS.ChapterIII.Gradient.Complexification.extend,`ANNS.ChapterIII.Gradient.Complexification.restrict_term,`ANNS.ChapterIII.Gradient.Complexification.positive_radius,`ANNS.ChapterIII.Gradient.Complexification.norm_compare,`ANNS.ChapterIII.Gradient.coordinates] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Gradient.real_line
    [`ANNS.ChapterIII.Gradient.resolution_one,`AnalyticAt.exists_eventuallyEq_pow_smul_ne_zero_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.Gradient.noncritical
    [`ANNS.ChapterIII.Gradient.open_set] [`ANNS.ChapterIII.Gradient.PrincipalResolution]
  checkReferences `ANNS.ChapterIII.Gradient.holomorphic_squares
    [`ANNS.ChapterIII.Gradient.formula_164,`ANNS.ChapterIII.ComplexGeometry.RealEquation.analytic_single] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
