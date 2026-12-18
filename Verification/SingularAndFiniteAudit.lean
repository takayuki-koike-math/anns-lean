import ANNS.ChapterIII.SingularAndFinite
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.formula_163
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.matrix
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.entry
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_52
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.analytic_via_reduction
#print axioms ANNS.ChapterIII.ComplexGeometry.Fermat.example_2_53
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.coherent_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.lemma_2_54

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.formula_163
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.tangent_criterion,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.tangent_inject,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.rank_add_nullity,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.subsystem,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.Level.smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.Level.le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.dimension_drop,`ringKrullDim_succ_le_of_surjective,`Oka.germAt_eq_iff,`ANNS.ChapterIII.ComplexGeometry.Slice.submersion_form,`ANNS.ChapterIII.ComplexGeometry.Slice.Frame.spans] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.matrix
    [`ANNS.ChapterIII.Jacobian.hol] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.entry
    [`ANNS.ChapterIII.Polydisc.coordD] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.analytic
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.quotient,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.component_criterion,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Jacobian.formula_163,`Oka.Grauert.LocalRank.analytic_rank_lt,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.regular_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.test,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.maximum_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.finite_union] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_52
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.analytic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.dense] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.analytic_via_reduction
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.decomposition,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.analytic_nilSupport,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.coherent_support,`Oka.Grauert.support_analytic_thickening,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.thickening,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.StalkComparison.of_eq] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.Fermat.example_2_53
    [`ANNS.ChapterIII.ComplexGeometry.Fermat.derivative,`ANNS.ChapterIII.ComplexGeometry.Fermat.partial_derivative,`ANNS.ChapterIII.ComplexGeometry.Fermat.in_chart,`ANNS.ChapterIII.ComplexGeometry.Fermat.submanifold,`ANNS.ChapterIII.ComplexGeometry.Fermat.singular_empty] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169
    [`Oka.Grauert.grauert,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.lift,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.reducedMap,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.atlas,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.thickening,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickModel.bound] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.coherent_direct
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169,`Oka.Grauert.zeroth] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.lemma_2_54
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.maximum,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.finite_local,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.detect,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.kernel_in_prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.local_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.dim_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.coherent_direct,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169,`Oka.Transfer.base_span,`Oka.Grauert.FibreStalk.pieces,`Oka.Grauert.zeroth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.formula_159,`ANNS.ChapterIII.Parametrization.finite_dimension] []
