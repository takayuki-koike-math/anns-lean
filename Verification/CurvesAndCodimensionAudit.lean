import ANNS.ChapterIII.CurvesAndCodimension
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.analytic
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.inverse_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.parametrization
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.global_irreducible
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.two
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.exact_branches
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.pure
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.singular_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.NodalCubic.example_2_47
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.double_line
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.crossing_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.components_vertex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.example_2_49
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_50
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.double_curve
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.formula_162
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.closed_add
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.pure_iff_branches
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.mixed_codim
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.mixed_not_hypersurface
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.singular_hypersurface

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.analytic
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.cubic_analytic,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.mem_mk,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.cubic_smul,`ANNS.ChapterIII.ComplexGeometry.Tautological.good_normalized] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_regular
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.homogeneous_analytic,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_mk,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.homogeneous_smul,`ANNS.ChapterIII.ComplexGeometry.Tautological.mk_regular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.inverse_regular
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.swap_ne,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.inverse_mk,`ANNS.ChapterIII.ComplexGeometry.Tautological.mk_regular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.parametrization
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.finite,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.onto,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.fibre_node,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.fibre_other,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.inverse_regular,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_inverse,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.inverse_nu,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.range_nu,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.kills,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.map_val,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.param_inj,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.node_iff,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.param_node,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_param,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_infinity,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.far_ne,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_mem,`Continuous.isProperMap] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.global_irreducible
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.irreducible,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.projective_irreducible,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.range_nu,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.nu_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.range_irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.canonical_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.irreducible_iff_connected,`ANNS.ChapterIII.ComplexGeometry.ProjectiveAtlas.standard_connected] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.smooth
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.sheet,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.sheet_at,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.open_image,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.chartMap_open] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.two
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.branch_cover,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.crossing,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.factors,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.root_exists,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.branch_irreducible,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.germ_le,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.tangent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.At.irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Two.of_trace,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.trace_irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.prime_equiv] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.exact_branches
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.two,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Two.exact_pair,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.uniqueness] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.pure
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.dimension_origin,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.localDimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.Irreducible.constant,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.trace_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.component_max,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_46] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.singular_iff
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.smooth_off,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.singular,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.embed_left,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.embed_range,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.back_regular,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.embed_regular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.atlas_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SmoothLocus.section_embedding] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.NodalCubic.example_2_47
    [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.global_irreducible,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.pure,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.singular_iff,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.exact_branches,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.all_dimension,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.reducible,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.two_branches,`ANNS.ChapterIII.ComplexGeometry.NodalCubic.tangent] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.double_line
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.reduced_smooth,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.w_pow,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.w_ne,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.singular,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.parameter_ne,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.nonzero_ideal,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.reduction_pure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.reduction,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.chart,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.nullstellensatz] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.crossing_dimension
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.node_pure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.dimension_line,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.dimension_max,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.pure_iff_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Two.dimension] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.components_vertex
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.plane_not_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.axis_not_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.plane_irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.axis_irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Two.of_trace,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Two.exact_pair] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.example_2_49
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.thick_pure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.double_line,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.components_vertex,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.dim_plane,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.dim_axis,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.not_pure,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.max_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.dimension_line] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_50
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.nonsingular_curve,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.remark_2_41,`ANNS.ChapterIII.ComplexGeometry.manifold_iff_nonSingular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.double_curve
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.w_ne,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.ThickLine.w_pow,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.ThickLine.irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.irreducible_iff_connected] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.formula_162
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.inside_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.cast_ambient,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.cast_inside,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.closed_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.local_finite] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.closed_add
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.formula_162,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.support_dimension,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.nullstellensatz,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.quotient_radical_dim] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.pure_iff_branches
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.pure_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.closed_add,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.pure_iff_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.mixed_codim
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.plane_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.axis_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.le_global,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.global_le,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.axis_dim,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.plane_dim] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.mixed_not_hypersurface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.plane_axis_value,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.line_dim] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.singular_hypersurface
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.crossing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.pure_one,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.of_pure,`ANNS.ChapterIII.ComplexGeometry.Node.vanishing,`ANNS.ChapterIII.ComplexGeometry.Node.singular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
