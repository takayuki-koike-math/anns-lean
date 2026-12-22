import ANNS
import ANNS.ChapterIII

open ANNS.ChapterIII ANNS.ChapterIII.Coherence TopologicalSpace

#check ANNS.ChapterII.SheafModules.kernelStalkIso
#check ANNS.ChapterIII.theorem_1_18_one_variable
#check ANNS.ChapterIII.definition_1_36
#check ANNS.ChapterIII.theorem_1_41

example (Ω : Opens (Fin 0 → ℂ)) : CoherentRing (holomorphicSheaf Ω) :=
  theorem_1_41_zero Ω

#check ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_i
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.theorem_2_12
#check ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.remark_2_15
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_20
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22
#check ANNS.ChapterIII.ComplexGeometry.LineDegree.remark_2_25
#check ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.mini_2_26

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.theorem_2_71
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.theorem_2_88

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.theorem_2_96
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Lelong.theorem_2_99
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Siu.theorem_2_103_of_analyticity
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_113
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.theorem_2_116
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dolbeault.ScalarForms.Smooth.lemma_2_118_general
#check ANNS.ChapterIII.ComplexGeometry.Kodaira.theorem_2_119
#check ANNS.ChapterIII.ComplexGeometry.Serre.duality
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DeRham.corollary_2_126
#check ANNS.ChapterIII.Cartan.theorem_2_162
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre.theorem_2_174

-- Chapter III in v0.63.0
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech.locally_free
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech.same_index
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.theorem_2_132_of_comparison
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.theorem_2_132_compact
#check ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134
#check ANNS.ChapterIII.ComplexGeometry.Multiplier.theorem_2_134_singular
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135_smooth
#check ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.theorem_2_136
#check ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.embedding_iff
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.definition_2_137
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.formula_192
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.proposition_2_138
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus.period_torus
#check ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139
#check ANNS.ChapterIII.ComplexGeometry.DivisorMetric.lemma_2_139_small
#check ANNS.ChapterIII.ComplexGeometry.DivisorMetric.example_2_140
#check ANNS.ChapterIII.ComplexGeometry.DivisorMetric.effective_of_weil
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_projective
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.bumping
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.StronglyPseudoconvex.expand
#check ANNS.ChapterIII.Cartan.theorem_2_162_A
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165_A
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.normalization
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Normalization.third_coherence
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.factorization
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SteinFactorization.IsFactorization
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SingularLocus.coherent_support
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.analytic_proper_image
#check ANNS.ChapterIII.ComplexGeometry.Chow.chow
#check ANNS.ChapterIII.ComplexGeometry.Chow.coordinates
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CoherentCech.shrinking
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.one_convex
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.convex
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction.remmert_general
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction.remmert_unique
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.exceptional_iff
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion.criterion
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.rossi
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump.intrinsic_rossi
#check ANNS.ChapterIII.Kazama.Suspension.BaseCurve.kazama
#check ANNS.ChapterIII.Kazama.Suspension.BaseCurve.kazama_of_norm
#check ANNS.ChapterIII.Kazama.Suspension.sheafZero
#check ANNS.ChapterIII.Kazama.Suspension.sheafOne
#check ANNS.ChapterIII.Kazama.Suspension.germ_isomorphisms
#check ANNS.ChapterIII.Kazama.Suspension.punctureGermIso
#check ANNS.ChapterIII.Kazama.Factorial.strict_implication
#check ANNS.ChapterIII.Kazama.Factorial.exponential_lower
#check ANNS.ChapterIII.Kazama.Suspension.Punctured.both_of_norm
#check ANNS.ChapterIII.Kazama.Suspension.Punctured.double_iff
#check ANNS.ChapterIII.UedaEstimate.Bundle.uniform_unique
#check ANNS.ChapterIII.UedaEstimate.Bundle.uniform
#check ANNS.ChapterIII.FiberExpansion.Line.classification
#check ANNS.ChapterIII.FiberExpansion.Line.infiniteIso
#check ANNS.ChapterIII.FiberExpansion.Line.coeff_criterion
#check ANNS.ChapterIII.FiberExpansion.Line.coeff_full
#check ANNS.ChapterIII.FiberExpansion.Line.asymptotic
#check ANNS.ChapterIII.FiberExpansion.Line.Nonseparated
#check ANNS.ChapterIII.FiberExpansion.Line.intermediate
#check ANNS.ChapterIII.FiberExpansion.Line.equation_246
#check ANNS.ChapterIII.FiberExpansion.Line.equation_246_pure
#check ANNS.ChapterIII.FiberExpansion.Line.equation_246_restrict
#check ANNS.ChapterIII.FiberExpansion.Line.equation_246_symm_restrict
#check ANNS.ChapterIII.FiberExpansion.Line.product_formula
#check ANNS.ChapterIII.FiberExpansion.Line.product_of_good
#check ANNS.ChapterIII.FiberExpansion.Line.lattice_product
#check ANNS.ChapterIII.FiberExpansion.Line.disc_classification
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_iv
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveIndex.exercise_III_2_i
