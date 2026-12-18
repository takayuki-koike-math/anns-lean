import ANNS.ChapterIII.GlobalGeometry
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.sheet_at
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.regular_slice
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.regular_basis
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.corollary_2_44
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.functions
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.atlas
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.oka_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.cover
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.locally_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.manifold_complement
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.branch_piece
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.family_finite
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.analytic_closure
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.maximal_closure
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.theorem_2_45
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.pure_iff_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_46
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.pure
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.maximum_components
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_48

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.sheet_at
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.of_embedding,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.section_embedding,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.at_open,`ANNS.ChapterIII.Parametrization.LocalSheet.window,`ANNS.ChapterIII.ComplexGeometry.IsSubmanifold.closedIso] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.regular_slice
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.sheet_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.irreducible_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.dimension,`ANNS.ChapterIII.Parametrization.connected_slice,`ANNS.ChapterIII.Parametrization.avoid_germ,`ANNS.ChapterIII.Parametrization.boxes_of_chart,`Oka.Third.Dominant.avoid] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.regular_basis
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.regular_slice,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.closed_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.open_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.closed_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.open_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ConnectedBasis.push,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ConnectedBasis.pull] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.corollary_2_44
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.regular_neighbourhoods,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.regular_avoiding,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.regular_basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Irreducible.finite_dimension,`ANNS.ChapterIII.Parametrization.connected_slice,`Oka.Third.Chart.clears,`Oka.Extension.riemann] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.functions
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.continuous_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.ext,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_values,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.represents] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.atlas
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.functions,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.open_chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.presentation,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.embeddings,`Oka.Grauert.LocalEmbeddings.atlas] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.oka_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.components,`Oka.Grauert.AnalyticSets.components] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.cover
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.atlas,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.component_preimage,`Oka.Grauert.AnalyticSets.cover,`Oka.Stein.IsStein.cartan] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.locally_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.atlas,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.component_preimage,`Oka.Grauert.AnalyticSets.locally_finite,`Oka.Stein.IsStein.cartan] []
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.manifold_complement
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.avoiding,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.regular_avoiding,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.propagate,`ANNS.ChapterIII.Parametrization.common_boundary] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.branch_piece
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.regular_basis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Component.remainder,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.components_irredundant,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.dimension_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.congr] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.family_finite
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.finite_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.finite_trace,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.branch_in_family,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.branch_piece,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.decompose] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.analytic_closure
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.assigned_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.analytic_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.branch_piece] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.maximal_closure
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.member,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.family_cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.family_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.identity,`Oka.Grauert.AnalyticSets.Irreducible.member,`Oka.Grauert.AnalyticSets.Irreducible.identity] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.theorem_2_45
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.part_closed_in_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.maximal_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.closure_maximal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.maximal_closure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.analytic_closure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.regularSet_dense,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.family_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.family_cover,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.branch_piece,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ReducedFunctions.atlas,`Oka.Grauert.AnalyticSets.Irreducible.member] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`Oka.Grauert.AnalyticSets.locally_finite,`Oka.Grauert.AnalyticSets.cover]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.pure_iff_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.branch_realized,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.branch_piece,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.component_max] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_46
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.pure_iff_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.irreducible_iff_connected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.regular_constant,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.maximal_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.component_max] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.pure
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_46,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.canonical_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.maximum_components
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.pure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.component_dim,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.realized,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.dim_at_regular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_48
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.dimension_near,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.maximum_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.formula_161,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.integer_closed,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.upper_semicontinuous,`LocallyFinite.iInter_compl_mem_nhds,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_46] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
