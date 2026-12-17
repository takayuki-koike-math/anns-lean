import ANNS.ChapterIII.SeveralVariables
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.Polydisc.cauchy_derivatives
#print axioms ANNS.ChapterIII.Polydisc.formula_120
#print axioms ANNS.ChapterIII.Polydisc.mixed_perm
#print axioms ANNS.ChapterIII.Polydisc.partial_eq
#print axioms ANNS.ChapterIII.Polydisc.weierstrass
#print axioms ANNS.ChapterIII.Holomorphic.compactAlgebra_complete
#print axioms ANNS.ChapterIII.CompactOpen.compact_seminorms
#print axioms ANNS.ChapterIII.Holomorphic.frechet
#print axioms ANNS.ChapterIII.Holomorphic.kerDbarEquiv
#print axioms ANNS.ChapterIII.Holomorphic.montel_sequence
#print axioms ANNS.ChapterIII.Jacobian.formula_121
#print axioms ANNS.ChapterIII.Jacobian.formula_122
#print axioms ANNS.ChapterIII.Flow.formula_123
#print axioms ANNS.ChapterIII.Jacobian.formula_124
#print axioms ANNS.ChapterIII.Jacobian.preserves_types
#print axioms ANNS.ChapterIII.Biholomorphic.inverse_theorem
#print axioms ANNS.ChapterIII.Implicit.implicit_theorem
#print axioms ANNS.ChapterIII.Implicit.Graph.unique
#print axioms ANNS.ChapterIII.Biholomorphic.dimension
#print axioms ANNS.ChapterIII.Biholomorphic.pullEquiv
#print axioms ANNS.ChapterIII.Biholomorphic.pushed_analytic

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
  checkReferences `ANNS.ChapterIII.Polydisc.cauchy_derivatives
    [`DifferentiableOn.circleIntegral_one_div_sub_pow_smul] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Polydisc.formula_120
    [`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Polydisc.weierstrass
    [`Oka.Preparation.holomorphic_locally_uniform_limit_fderiv] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Holomorphic.kerDbarEquiv
    [`ANNS.FrechetOpen.isOpenMap_frechet,`ANNS.ChapterIII.Hartogs.separate_iff_analytic] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Holomorphic.montel_sequence
    [`Oka.Preparation.holomorphic_locally_uniform_limit_fderiv,`ANNS.SmoothFunctions.isCompact_of_closed_bounded,`ANNS.ChapterIII.Holomorphic.kernelEquiv] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Flow.formula_123
    [`ANNS.ChapterI.corollary_4_19,`ANNS.LocalFlows.eqOn_of_eq,`ANNS.ChapterIII.Flow.variation_B,`ANNS.ChapterIII.Hartogs.separate_iff_analytic] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Jacobian.formula_124
    [`LinearMap.det_restrictScalars,`Algebra.norm_complex_apply] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Biholomorphic.inverse_theorem
    [`Oka.Stein.inverse_germ,`HasStrictFDerivAt.map_nhds_eq_of_surj] [`Oka.AnalyticSheaf.oka_first]
  checkReferences `ANNS.ChapterIII.Implicit.implicit_theorem
    [`Oka.Stein.inverse_germ,`ANNS.ChapterIII.Implicit.block_bijective] [`Oka.AnalyticSheaf.oka_first]
