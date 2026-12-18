import ANNS.ChapterIII.LocalGeometry
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37_sheaf
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.exponent_near
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.common_generators
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.inverseImage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.coherentImage
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.definition_2_38
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.chart_comp
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.onSpaces
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.comparison
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.duality
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.definition_2_39
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.local_decomposition
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.branches_card
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.double_point
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.least_equations
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.component_max
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.hol_dimension
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.remark_2_41
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.node_pure
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.connected_example
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.singular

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.formula_157,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.germ_radical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.quotient_radical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.project_radical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.model_radical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.unique_zero_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.independent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.generators,`Oka.Nullstellensatz.radical_iff,`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.presentation] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`Oka.Second.okaII]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37_sheaf
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.sheaf_stalk,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.formula_157,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.radical_stalk,`Oka.Nullstellensatz.radical_iff] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`Oka.Second.okaII]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.exponent_near
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.local_power,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.nullstellensatz] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`Oka.Second.okaII]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.finite_vanishing,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.quotient_generators,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.map_closed,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.open_finite,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.map_open,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.joint_zeros,`ANNS.ChapterIII.ComplexGeometry.IsComplexSpace.coherent,`ANNS.ChapterIII.ComplexGeometry.Atlas.vanishing_coherent,`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.presentation,`Oka.AnalyticSheaf.oka_first,`Oka.Grauert.Atlas.ideal_finite,`Oka.Second.okaII] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.formula_157,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.local_decomposition]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.common_generators
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.atPoint_span] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.formula_157,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.local_decomposition]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.inverseImage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.quotientIso,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.shortExact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.AdditiveEmbedding.counit_stalk,`ANNS.ChapterII.OrderedCech.Comparison.BaseMap.stalkUnit_germ] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.formula_157,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.local_decomposition]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.coherentImage
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.image_analytic,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.remark_2_164,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.shortExact,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`ANNS.ChapterIII.Coherence.coherent_right] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.formula_157,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.local_decomposition]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.definition_2_38
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_eq,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37_sheaf,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_coherent,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163,`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.closed_space] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.chart_comp
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.matching,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.nil_image,`ANNS.ChapterIII.ComplexGeometry.IteratedQuotient.exists_over,`Ideal.map_radical_of_surjective] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.onSpaces
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.functor,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.map_comp,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.kills] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.comparison
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.thick_radical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.thick,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.node_singular,`ANNS.ChapterIII.ComplexGeometry.Node.singular] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.duality
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.reverse,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.zero_germ_inverse,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.definition_2_39
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.reduction_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.domain_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.irreducible_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.Irreducible.prime,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.localRing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.local_decomposition
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.finite_components,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.minimal_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.decompose,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.uniqueness,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.member_of_cover,`Ideal.sInf_minimalPrimes,`Ideal.finite_minimalPrimes_of_isNoetherianRing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.branches_card
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.exact_branches,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.line_irreducible,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.NodeBranches.comap,`ANNS.ChapterIII.ComplexGeometry.Node.prime,`ANNS.ChapterIII.ComplexGeometry.Node.other,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.uniqueness] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.double_point
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.thick_local,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.one_point,`ANNS.ChapterIII.ComplexGeometry.Atlas.DoublePoint.not_reduced_stalk] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.least_equations
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.isolated_exists,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.isolated_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.isolated_radical,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.singleton_germ,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.parameters_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.parameters_exist,`Ideal.exists_finset_card_eq_height_of_isNoetherianRing] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.component_max
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.formula_159,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.by_minimal_primes,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.local_branches,`ANNS.Codimension.quotient_dimension,`Ideal.exists_minimalPrimes_le] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.hol_dimension
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.parameters_bound,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.hol_lower,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.coordinate_prime,`Oka.Grauert.Coordinate.kernel,`ANNS.ChapterIII.Weierstrass.maximal_eq_coordinates,`ANNS.ChapterIII.Weierstrass.theorem_1_32] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.remark_2_41
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.local_modeled,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.hol_dimension] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.node_pure
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.node_center,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.hypersurface,`ANNS.ChapterIII.ComplexGeometry.Node.node_ideal] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.connected_example
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.connected,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.axis_dim,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.plane_dim,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.quotient_inf,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.canonical,`ANNS.ChapterIII.ComplexGeometry.LocalComparison.modeled] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.singular
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.line_dim,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.Mixed.vertex_dim] [`Oka.Stein.IsStein.cartan,`Oka.Stein.Thickening.cartan,`Oka.Stein.domain_theoremB]
