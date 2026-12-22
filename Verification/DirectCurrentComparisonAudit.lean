import ANNS.ChapterIII.DirectCurrentComparison
import Lean

open Lean Elab Command

#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_hom_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_standard
#print axioms ANNS.ChapterIII.SiuLevels.theorem_2_103_direct
#print axioms ANNS.ChapterIII.SiuLevels.formula_175_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.formula_195_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.unique_intersection
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.tensor_direct
#print axioms ANNS.ChapterIII.RegularIntegration.prime_terms
#print axioms ANNS.ChapterIII.RegularIntegration.divisor_isIntegral
#print axioms ANNS.ChapterIII.RegularIntegration.isDivisorIntegral_iff
#print axioms ANNS.ChapterIII.RegularIntegration.isDivisorIntegral_iff_formula
#print axioms ANNS.ChapterIII.RegularIntegration.divisor_formula
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.Realizes.stokes
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.restriction_2_100
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.intrinsic_exact
#print axioms ANNS.ChapterIII.ComplexGeometry.DivisorMetric.intrinsic_class
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.of_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.toRegular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.isIntegral_iff_regular
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.eq_current
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.unique
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.isIntegral
#print axioms ANNS.ChapterIII.RegularIntegration.source_eq_integral
#print axioms ANNS.ChapterIII.RegularIntegration.computes_iff_formula
#print axioms ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.eq_current
#print axioms ANNS.ChapterIII.RegularIntegration.of_source_integral
#print axioms ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.of_match
#print axioms ANNS.ChapterIII.RegularIntegration.proper_iff
#print axioms ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.agree
#print axioms ANNS.ChapterIII.RegularIntegration.model_formula_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.family_exists_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.single_iff
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.IsIntegral.slices
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.ordinary_slices
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_direct
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_173
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.Formula.coefficients
#print axioms ANNS.ChapterIII.SiuLevels.theorem_2_103_loci
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Result.decomposition
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.Result.for_potential
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.IsDecomposition.reindex
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.clean_ae
#print axioms ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source.uniform_majorant
#print axioms ANNS.ChapterIII.RegularIntegration.cut_coord_near
#print axioms ANNS.ChapterIII.RegularIntegration.coord_add
#print axioms ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.coord_agree
#print axioms ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.cut_stokes
#print axioms ANNS.ChapterIII.RegularIntegration.exterior_congr
#print axioms ANNS.ChapterIII.RegularIntegration.germ_test
#print axioms ANNS.ChapterIII.RegularIntegration.scalar_exterior
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.base_value_change
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarCoeff
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarCoeff_change
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarAlt
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarAlt_smooth
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarAlt_change
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarAlt_add
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarAlt_d
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.ambientScalar
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalar_read
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalar_read_d
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarTest
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarTest_read
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.independentTest
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.test_add
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.directTrace
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.scalarTest_product
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.choices
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.symmetric
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.model
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.classes
#print axioms ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.first_chern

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
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_direct
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.isIntegral_iff_regular,`ANNS.ChapterIII.RegularIntegration.theorem_2_96] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_hom_direct
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.family_exists_direct,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96_direct] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99_standard
    [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.formula_iff,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.DivisorCurrent.remark_2_98_direct] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.theorem_2_103_direct
    [`ANNS.ChapterIII.SiuLevels.theorem_2_103_terms,`ANNS.ChapterIII.RegularIntegration.prime_terms] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.SiuLevels.formula_175_direct
    [`ANNS.ChapterIII.SiuLevels.theorem_2_103_direct,`ANNS.ChapterIII.RegularIntegration.prime_terms] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139_direct
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139,`ANNS.ChapterIII.RegularIntegration.divisor_isIntegral] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.DivisorMetric.formula_195_direct
    [`ANNS.ChapterIII.ComplexGeometry.DivisorMetric.formula_195,`ANNS.ChapterIII.RegularIntegration.divisor_isIntegral] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.unique_intersection
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.choices,`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.first_chern,`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.directTrace,`ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.cut_stokes] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
  checkReferences `ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.tensor_direct
    [`ANNS.ChapterIII.ComplexGeometry.CurveMass.OnSubset.directTrace,`ANNS.ChapterIII.RegularIntegration.IsRegularIntegral.cut_stokes] [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PrincipalizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.DesingularizationInput,`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.SingularDiskInput]
