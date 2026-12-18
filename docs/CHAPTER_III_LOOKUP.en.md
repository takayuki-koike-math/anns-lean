# Chapter III by number

[日本語](CHAPTER_III_LOOKUP.md) · [All chapters](THEOREM_INDEX.md)

Select a number for the scope and a declaration for its source. Pages refer to the printed notes.
The headings summarize each topic. The Appendix column points to solutions.

Lean checked the proofs for 107 entries. 5 further proofs require explicit external inputs. The other 31 record definitions or conventions.
Check the match with the original statement separately.

The table covers III.1.1–45 and III.2.1–95, 163, 164 and 169. See also the [formulas and text passages](CHAPTER_III_SUPPLEMENT.md). For III.1.37 only the mathematical content is included.
III.2.55 assumes [real analytic triangulation](ASSUMPTIONS.md#real-analytic-triangulation). III.2.57 assumes [local principalization](ASSUMPTIONS.md#local-principal-resolution). III.2.71 assumes [local principalization by blowups](ASSUMPTIONS.md#local-principalization). This gives the input to III.2.57. III.2.72 assumes a [locally finite resolution tower](ASSUMPTIONS.md#desingularization-tower). The converse in III.2.88 uses the [disk criterion at singular points](ASSUMPTIONS.md#singular-disk-criterion) of the reduction. III.2.56 starts with a given triangulation.
See the [guide to Chapter III](CHAPTER_III.md) for the assumptions and use of Oka.


## §1

| ANNS | Topic | Page | Appendix | Example declaration |
| --- | --- | ---: | ---: | --- |
| [III.1.1](THEOREM_INDEX.md#iii-1-1) | The complexified tangent space and its two eigenspaces | 333 | — | [`ANNS.ChapterIII.ComplexTangent.remark_1_1`](../ANNS/ChapterIII/ComplexFrame.lean#L44) |
| [III.1.2](THEOREM_INDEX.md#iii-1-2) | Currents induced by forms and complex conjugation | 334 | 890 | [`ANNS.ChapterIII.FormConjugation.mini_exercise_1_2`](../ANNS/ChapterIII/ConjugateWedge.lean#L52) |
| [III.1.3](THEOREM_INDEX.md#iii-1-3) | Real (1,1)-forms, Hermitian metrics and real metrics | 336 | — | [`ANNS.ChapterIII.OneOne.formula_95`](../ANNS/ChapterIII/FundamentalForm.lean#L28) |
| [III.1.4](THEOREM_INDEX.md#iii-1-4) | The metric and complex structure in real coordinates | 337 | 890 | [`ANNS.ChapterIII.OneOne.mini_exercise_1_4`](../ANNS/ChapterIII/FundamentalForm.lean#L87) |
| [III.1.5](THEOREM_INDEX.md#iii-1-5) | Definition · Semipositive (p,p)-forms and currents | 337 | — | [`ANNS.ChapterIII.Bidegree.SemipositiveAt`](../ANNS/ChapterIII/TestWedge.lean#L55) |
| [III.1.6](THEOREM_INDEX.md#iii-1-6) | Strong and weak positivity in bidegrees (1,1) and (n,n) | 337 | — | [`ANNS.ChapterIII.Bidegree.remark_1_6_one`](../ANNS/ChapterIII/StrongPositive.lean#L82) |
| [III.1.7](THEOREM_INDEX.md#iii-1-7) | Testing semipositivity by affine pullbacks | 338 | — | [`ANNS.ChapterIII.Bidegree.lemma_1_7_coordinates`](../ANNS/ChapterIII/WeakPositive.lean#L35) |
| [III.1.8](THEOREM_INDEX.md#iii-1-8) | Normal form in unitary affine coordinates | 339 | — | [`ANNS.ChapterIII.NormalCoordinates.formula_96`](../ANNS/ChapterIII/NormalPullback.lean#L40) |
| [III.1.9](THEOREM_INDEX.md#iii-1-9) | Closedness and elimination of first-order terms by a quadratic change of coordinates | 340 | — | [`ANNS.ChapterIII.NormalCoordinates.lemma_1_9_pullback`](../ANNS/ChapterIII/NormalPullback.lean#L58) |
| [III.1.10](THEOREM_INDEX.md#iii-1-10) | The squares of ∂ and ∂̄ and their anticommutation | 342 | 892 | [`ANNS.ChapterIII.Bidegree.mini_exercise_1_10`](../ANNS/ChapterIII/Dolbeault.lean#L60) |
| [III.1.11](THEOREM_INDEX.md#iii-1-11) | The trace of the complex Hessian, dᶜ and harmonicity | 343 | — | [`ANNS.ChapterIII.Levi.remark_1_11`](../ANNS/ChapterIII/HessianTrace.lean#L69) |
| [III.1.12](THEOREM_INDEX.md#iii-1-12) | Ratios of defining functions, complex tangent spaces and transformation of the Levi form | 345 | 893 | [`ANNS.ChapterIII.Hypersurface.mini_exercise_1_12_iv`](../ANNS/ChapterIII/LeviInertia.lean#L52) |
| [III.1.13](THEOREM_INDEX.md#iii-1-13) | Rank and sign reversal without a choice of side | 346 | — | [`ANNS.ChapterIII.Hypersurface.remark_1_13`](../ANNS/ChapterIII/LeviInertia.lean#L68) |
| [III.1.14](THEOREM_INDEX.md#iii-1-14) | Quadratic normal form and remainder for a real hypersurface | 346 | — | [`ANNS.ChapterIII.Hypersurface.lemma_1_14`](../ANNS/ChapterIII/HypersurfaceNormal.lean#L48) |
| [III.1.15](THEOREM_INDEX.md#iii-1-15) | Normal form for a curve in one complex variable | 351 | — | [`ANNS.ChapterIII.Hypersurface.remark_1_15`](../ANNS/ChapterIII/CurveNormal.lean#L42) |
| [III.1.16](THEOREM_INDEX.md#iii-1-16) | dᶜ, the exterior derivative, Lie brackets and Levi flatness | 351 | 895 | [`ANNS.ChapterIII.Hypersurface.mini_exercise_1_16_iv`](../ANNS/ChapterIII/LeviFlat.lean#L64) |
| [III.1.17](THEOREM_INDEX.md#iii-1-17) | Levi flatness and point leaves in complex dimension one | 352 | — | [`ANNS.ChapterIII.Hypersurface.remark_1_17`](../ANNS/ChapterIII/CurveTangent.lean#L40) |
| [III.1.18](THEOREM_INDEX.md#iii-1-18) | Separate holomorphy, series expansions and the classical and weak Cauchy–Riemann equations | 353 | — | [`ANNS.ChapterIII.theorem_1_18`](../ANNS/ChapterIII/HartogsWeak.lean#L66) |
| [III.1.19](THEOREM_INDEX.md#iii-1-19) | Existence and uniqueness of a holomorphic representative of a weak solution | 353 | — | [`ANNS.ChapterIII.remark_1_19`](../ANNS/ChapterIII/HartogsWeak.lean#L46) |
| [III.1.20](THEOREM_INDEX.md#iii-1-20) | From separate to joint holomorphy | 354 | — | [`ANNS.ChapterIII.Hartogs.Separate.analytic`](../ANNS/ChapterIII/HartogsSeparate.lean#L22) |
| [III.1.21](THEOREM_INDEX.md#iii-1-21) | Holomorphic dependence of Taylor coefficients of slices | 358 | 897 | [`ANNS.ChapterIII.Hartogs.mini_exercise_1_21`](../ANNS/ChapterIII/HartogsInduction.lean#L34) |
| [III.1.22](THEOREM_INDEX.md#iii-1-22) | Hartogs’ theorem in arbitrary dimension | 358 | — | [`ANNS.ChapterIII.Hartogs.Separate.analytic`](../ANNS/ChapterIII/HartogsSeparate.lean#L22) |
| [III.1.23](THEOREM_INDEX.md#iii-1-23) | Multiple series on polydiscs and expansions in selected variables | 358 | — | [`ANNS.ChapterIII.PowerSeries.remark_1_23_separate`](../ANNS/ChapterIII/HartogsExpansion.lean#L58) |
| [III.1.24](THEOREM_INDEX.md#iii-1-24) | Spherical L² norms and Taylor remainders in selected variables | 361 | — | [`ANNS.ChapterIII.Hardy.remark_1_24`](../ANNS/ChapterIII/HardyDiscNorm.lean#L22) |
| [III.1.25](THEOREM_INDEX.md#iii-1-25) | Existence of normal coordinates and Riemannian volume | 376 | — | [`ANNS.ChapterIII.NormalCoordinates.remark_1_25`](../ANNS/ChapterIII/HolomorphicCoordinates.lean#L50) |
| [III.1.26](THEOREM_INDEX.md#iii-1-26) | Definition · Order in the last variable and Weierstrass polynomials | 377 | — | [`ANNS.ChapterIII.Weierstrass.Regular`](../ANNS/ChapterIII/RegularOrder.lean#L79) |
| [III.1.27](THEOREM_INDEX.md#iii-1-27) | Realizing a completion by holomorphic functions | 377 | — | [`ANNS.ChapterIII.Hardy.remark_1_27`](../ANNS/ChapterIII/HardyIdentification.lean#L100) |
| [III.1.28](THEOREM_INDEX.md#iii-1-28) | Weierstrass division | 379 | — | [`ANNS.ChapterIII.Weierstrass.theorem_1_28`](../ANNS/ChapterIII/WeierstrassDivision.lean#L80) |
| [III.1.29](THEOREM_INDEX.md#iii-1-29) | Weierstrass preparation | 380 | — | [`ANNS.ChapterIII.Weierstrass.theorem_1_29`](../ANNS/ChapterIII/Preparation.lean#L72) |
| [III.1.30](THEOREM_INDEX.md#iii-1-30) | Changing coordinates to a regular direction and the local ring | 381 | — | [`ANNS.ChapterIII.Weierstrass.lemma_1_30`](../ANNS/ChapterIII/RegularCoordinates.lean#L38) |
| [III.1.31](THEOREM_INDEX.md#iii-1-31) | Quotients of polynomial and germ rings and the finite free basis | 382 | — | [`ANNS.ChapterIII.Weierstrass.proposition_1_31_algebra`](../ANNS/ChapterIII/WeierstrassQuotient.lean#L84) |
| [III.1.32](THEOREM_INDEX.md#iii-1-32) | Noetherian local rings of holomorphic germs | 382 | — | [`ANNS.ChapterIII.theorem_1_32`](../ANNS/ChapterIII/StalkAlgebra.lean#L45) |
| [III.1.33](THEOREM_INDEX.md#iii-1-33) | Unique factorization in the stalk of the structure sheaf | 383 | — | [`ANNS.ChapterIII.theorem_1_33`](../ANNS/ChapterIII/StalkAlgebra.lean#L50) |
| [III.1.34](THEOREM_INDEX.md#iii-1-34) | Noetherian quotients and a nonreduced double point | 384 | — | [`ANNS.ChapterIII.remark_1_34`](../ANNS/ChapterIII/StalkAlgebra.lean#L66) |
| [III.1.35](THEOREM_INDEX.md#iii-1-35) | Definition · Notation for a sheaf of rings and the sheaf of relations | 384 | — | [`ANNS.ChapterIII.Coherence.Relations`](../ANNS/ChapterIII/Relations.lean#L61) |
| [III.1.36](THEOREM_INDEX.md#iii-1-36) | Definition · Local finite generation and coherence of sheaves | 384 | — | [`ANNS.ChapterIII.definition_1_36`](../ANNS/ChapterIII/CoherentDefinition.lean#L85) |
| [III.1.37](THEOREM_INDEX.md#iii-1-37) | Mathematical content · Common generators near a point and the epimorphism in (135) | 384 | — | [`ANNS.ChapterIII.remark_1_37`](../ANNS/ChapterIII/GenerationEpi.lean#L93) |
| [III.1.38](THEOREM_INDEX.md#iii-1-38) | Two noncoherent vanishing ideal sheaves | 386 | — | [`ANNS.ChapterIII.example_1_38`](../ANNS/ChapterIII/NoncoherentIdeals.lean#L67) |
| [III.1.39](THEOREM_INDEX.md#iii-1-39) | The three-lemma for coherent sheaves | 387 | — | [`ANNS.ChapterIII.proposition_1_39`](../ANNS/ChapterIII/ThreeLemma.lean#L69) |
| [III.1.40](THEOREM_INDEX.md#iii-1-40) | Kernels of rectangular matrices of sections | 387 | — | [`ANNS.ChapterIII.lemma_1_40`](../ANNS/ChapterIII/MatrixKernel.lean#L96) |
| [III.1.41](THEOREM_INDEX.md#iii-1-41) | Oka’s first coherence theorem for the structure sheaf | 388 | — | [`ANNS.ChapterIII.theorem_1_41`](../ANNS/ChapterIII/OkaFirst.lean#L27) |
| [III.1.42](THEOREM_INDEX.md#iii-1-42) | Polynomial relations of bounded degree on a product neighborhood | 388 | — | [`ANNS.ChapterIII.lemma_1_42`](../ANNS/ChapterIII/PolynomialRelations.lean#L108) |
| [III.1.43](THEOREM_INDEX.md#iii-1-43) | Locally finitely generated subsheaves and ideal sheaves | 392 | — | [`ANNS.ChapterIII.proposition_1_43`](../ANNS/ChapterIII/AnalyticIdeals.lean#L37) |
| [III.1.44](THEOREM_INDEX.md#iii-1-44) | The strong Noetherian property for coherent subsheaves | 392 | — | [`ANNS.ChapterIII.theorem_1_44`](../ANNS/ChapterIII/StrongNoetherian.lean#L67) |
| [III.1.45](THEOREM_INDEX.md#iii-1-45) | Ideals generated by arbitrary families of global sections | 395 | — | [`ANNS.ChapterIII.corollary_1_45`](../ANNS/ChapterIII/GeneratedIdeal.lean#L102) |

## §2

| ANNS | Topic | Page | Appendix | Example declaration |
| --- | --- | ---: | ---: | --- |
| [III.2.1](THEOREM_INDEX.md#iii-2-1) | Definition · Complex manifolds as locally ringed spaces | 396 | — | [`ANNS.ChapterIII.ComplexGeometry.definition_2_1`](../ANNS/ChapterIII/ComplexManifold.lean#L42) |
| [III.2.2](THEOREM_INDEX.md#iii-2-2) | Definition · Holomorphic maps, biholomorphisms and morphisms of locally ringed spaces | 397 | — | [`ANNS.ChapterIII.ComplexGeometry.Modeled.mapEquiv`](../ANNS/ChapterIII/ManifoldMaps.lean#L47) |
| [III.2.3](THEOREM_INDEX.md#iii-2-3) | Open submanifolds, coverings, projective spaces, products and fiber bundles | 398 | — | [`ANNS.ChapterIII.ComplexGeometry.example_2_3_open`](../ANNS/ChapterIII/ComplexOpen.lean#L66) |
| [III.2.4](THEOREM_INDEX.md#iii-2-4) | Riemann surfaces, complex curves and complex surfaces | 399 | — | [`ANNS.ChapterIII.ComplexGeometry.riemann_sphere`](../ANNS/ChapterIII/RiemannSurfaces.lean#L62) |
| [III.2.5](THEOREM_INDEX.md#iii-2-5) | Coherence of the structure sheaf and unique factorization in Noetherian local rings | 399 | — | [`ANNS.ChapterIII.ComplexGeometry.corollary_2_5`](../ANNS/ChapterIII/ManifoldLocalRings.lean#L58) |
| [III.2.6](THEOREM_INDEX.md#iii-2-6) | Hermitian metrics, fundamental forms and Kähler normal coordinates | 401 | — | [`ANNS.ChapterIII.ComplexGeometry.Fundamental.remark_2_6`](../ANNS/ChapterIII/GlobalFundamental.lean#L78) |
| [III.2.7](THEOREM_INDEX.md#iii-2-7) | Definition · Complex submanifolds and holomorphic equations with independent differentials | 401 | — | [`ANNS.ChapterIII.ComplexGeometry.definition_2_7`](../ANNS/ChapterIII/IndependentEquations.lean#L63) |
| [III.2.8](THEOREM_INDEX.md#iii-2-8) | Coherence of the vanishing ideal of a submanifold and inverse image of the quotient sheaf | 401 | 898 | [`ANNS.ChapterIII.ComplexGeometry.mini_exercise_2_8_i`](../ANNS/ChapterIII/SliceAnalytic.lean#L74) |
| [III.2.9](THEOREM_INDEX.md#iii-2-9) | Definition · Holomorphic immersions, embeddings and images of proper embeddings | 402 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_9`](../ANNS/ChapterIII/ImmersionTests.lean#L47) |
| [III.2.10](THEOREM_INDEX.md#iii-2-10) | Holomorphic coordinates on Levi leaves and immersion of the inclusion | 402 | 898 | [`ANNS.ChapterIII.ComplexGeometry.LeviLeaf.Integral.mini_exercise_2_10_iii`](../ANNS/ChapterIII/LeafAtlas.lean#L66) |
| [III.2.11](THEOREM_INDEX.md#iii-2-11) | Definition · Holomorphic vector bundles, local frames and transition functions | 403 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.definition_2_11`](../ANNS/ChapterIII/HolomorphicBundle.lean#L79) |
| [III.2.12](THEOREM_INDEX.md#iii-2-12) | Classification of holomorphic vector bundles by locally free sheaves | 404 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.theorem_2_12`](../ANNS/ChapterIII/BundleClassification.lean#L68) |
| [III.2.13](THEOREM_INDEX.md#iii-2-13) | Rank jumps, kernels, images, cokernels and the Hom bundle | 405 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.RankJump.remark_2_13`](../ANNS/ChapterIII/RankJump.lean#L79) |
| [III.2.14](THEOREM_INDEX.md#iii-2-14) | Trivial, tangent, cotangent and tautological bundles | 406 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.example_2_14_trivial`](../ANNS/ChapterIII/TrivialBundleFree.lean#L59) |
| [III.2.15](THEOREM_INDEX.md#iii-2-15) | Blowing up a point and the exceptional divisor | 407 | — | [`ANNS.ChapterIII.ComplexGeometry.PointBlowup.Center.remark_2_15`](../ANNS/ChapterIII/ManifoldBlowup.lean#L36) |
| [III.2.16](THEOREM_INDEX.md#iii-2-16) | Coherence of finite locally free sheaves and of kernels, images and cokernels | 407 | — | [`ANNS.ChapterIII.ComplexGeometry.corollary_2_16`](../ANNS/ChapterIII/BundleCoherence.lean#L30) |
| [III.2.17](THEOREM_INDEX.md#iii-2-17) | The Dolbeault operator on bundle-valued forms and the sheaf of holomorphic forms | 409 | 899 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.mini_exercise_2_17_i`](../ANNS/ChapterIII/BundleDolbeault.lean#L73) |
| [III.2.18](THEOREM_INDEX.md#iii-2-18) | Sheaf and bundle notation, the ideal of a point and twists on projective space | 409 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.maximalIdealEquiv`](../ANNS/ChapterIII/PointIdealEquiv.lean#L53) |
| [III.2.19](THEOREM_INDEX.md#iii-2-19) | Definition · Connections on sections and their extension to bundle-valued forms | 411 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.definition_2_19`](../ANNS/ChapterIII/ConnectionEquivalence.lean#L85) |
| [III.2.20](THEOREM_INDEX.md#iii-2-20) | Existence and uniqueness of the Chern connection | 412 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_20`](../ANNS/ChapterIII/ChernConnection.lean#L81) |
| [III.2.21](THEOREM_INDEX.md#iii-2-21) | Ratios of line bundle metrics and independence of the curvature class | 413 | 900 | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.mini_2_21`](../ANNS/ChapterIII/LineIndependence.lean#L63) |
| [III.2.22](THEOREM_INDEX.md#iii-2-22) | The first Chern class, curvature and holomorphic pullback | 413 | — | [`ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Metric.proposition_2_22`](../ANNS/ChapterIII/ChernRepresentative.lean#L71) |
| [III.2.23](THEOREM_INDEX.md#iii-2-23) | Three tangent bundle metrics on the projective line, the plane and the unit disc | 414 | — | [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.example_2_23_i`](../ANNS/ChapterIII/ProjectiveMass.lean#L58) |
| [III.2.24](THEOREM_INDEX.md#iii-2-24) | When is curvature a constant multiple of the fundamental form? | 414 | — | [`ANNS.ChapterIII.FubiniStudy.remark_2_24`](../ANNS/ChapterIII/ThreeCoefficients.lean#L65) |
| [III.2.25](THEOREM_INDEX.md#iii-2-25) | Degrees and signs for the tangent and tautological bundles on the projective line | 415 | — | [`ANNS.ChapterIII.ComplexGeometry.LineDegree.remark_2_25`](../ANNS/ChapterIII/DegreeSummary.lean#L46) |
| [III.2.26](THEOREM_INDEX.md#iii-2-26) | The Fubini–Study metric on the quotient line and positivity of its curvature | 415 | 900 | [`ANNS.ChapterIII.ComplexGeometry.ProjectiveMetric.QuotientLine.mini_2_26`](../ANNS/ChapterIII/FubiniStudyMetric.lean#L58) |
| [III.2.27](THEOREM_INDEX.md#iii-2-27) | Definition · Analytic subsets and stalks of their vanishing ideals | 415 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_27`](../ANNS/ChapterIII/AnalyticZeroSet.lean#L40) |
| [III.2.28](THEOREM_INDEX.md#iii-2-28) | Definition · Closed analytic subspaces and their structure sheaves | 416 | — | [`ANNS.ChapterIII.ComplexGeometry.DefiningIdeal.definition_2_28`](../ANNS/ChapterIII/ClosedSubspace.lean#L49) |
| [III.2.29](THEOREM_INDEX.md#iii-2-29) | Definition · Complex spaces, singularities and reducedness | 416 | — | [`ANNS.ChapterIII.ComplexGeometry.definition_2_29`](../ANNS/ChapterIII/ComplexSpace.lean#L44) |
| [III.2.30](THEOREM_INDEX.md#iii-2-30) | Local compactness of the analytic topology | 417 | — | [`ANNS.ChapterIII.ComplexGeometry.remark_2_30`](../ANNS/ChapterIII/ComplexLocalCompact.lean#L38) |
| [III.2.31](THEOREM_INDEX.md#iii-2-31) | Manifolds, simple and double points, and two intersecting lines | 417 | — | [`ANNS.ChapterIII.ComplexGeometry.example_2_31_i`](../ANNS/ChapterIII/ComplexModels.lean#L26) |
| [III.2.32](THEOREM_INDEX.md#iii-2-32) | Two closed sets that are not analytic | 418 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.PlaneAnalytic.example_2_32`](../ANNS/ChapterIII/NonanalyticExamples.lean#L60) |
| [III.2.33](THEOREM_INDEX.md#iii-2-33) | Definition · Holomorphic maps of complex spaces and induced maps on quotients | 418 | — | [`ANNS.ChapterIII.ComplexGeometry.CpxSp.definition_2_33`](../ANNS/ChapterIII/ComplexSpaceMaps.lean#L38) |
| [III.2.34](THEOREM_INDEX.md#iii-2-34) | Local ambient lifts of morphisms of quotients | 419 | 900 | [`ANNS.ChapterIII.ComplexGeometry.LocalCoordinates.mini_exercise_2_34`](../ANNS/ChapterIII/AmbientRealization.lean#L66) |
| [III.2.35](THEOREM_INDEX.md#iii-2-35) | Definition · The category of complex spaces and endomorphisms of the double point | 419 | — | [`ANNS.ChapterIII.ComplexGeometry.CpxSp.definition_2_35`](../ANNS/ChapterIII/ComplexSpaceMaps.lean#L41) |
| [III.2.36](THEOREM_INDEX.md#iii-2-36) | Coherence of the structure sheaf and closed complex subspaces | 419 | — | [`ANNS.ChapterIII.ComplexGeometry.proposition_2_36`](../ANNS/ChapterIII/ClosedComplexSpace.lean#L54) |
| [III.2.37](THEOREM_INDEX.md#iii-2-37) | Rückert’s Nullstellensatz and radicals of ideal sheaves | 420 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_37`](../ANNS/ChapterIII/AnalyticSetGerms.lean#L68) |
| [III.2.38](THEOREM_INDEX.md#iii-2-38) | Definition · Reduction and the canonical reduced structure on an analytic subset | 421 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Reduction.definition_2_38`](../ANNS/ChapterIII/ReductionSpace.lean#L66) |
| [III.2.39](THEOREM_INDEX.md#iii-2-39) | Definition · Irreducibility and the finite decomposition into local branches | 422 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Branches.definition_2_39`](../ANNS/ChapterIII/IrreducibleSpace.lean#L67) |
| [III.2.40](THEOREM_INDEX.md#iii-2-40) | Definition · Local and global dimension and isolated common zeros | 422 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.definition_2_40`](../ANNS/ChapterIII/SpaceDimension.lean#L92) |
| [III.2.41](THEOREM_INDEX.md#iii-2-41) | Pure dimension and a connected space of mixed dimension | 423 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.remark_2_41`](../ANNS/ChapterIII/PureDimension.lean#L56) |
| [III.2.42](THEOREM_INDEX.md#iii-2-42) | Branched coverings and the projection of a parabola | 424 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.Ramification.Square.example_2_42`](../ANNS/ChapterIII/ParabolaProjection.lean#L60) |
| [III.2.43](THEOREM_INDEX.md#iii-2-43) | The local parametrization theorem | 424 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Euclidean.theorem_2_43`](../ANNS/ChapterIII/DomainParametrization.lean#L41) |
| [III.2.44](THEOREM_INDEX.md#iii-2-44) | Local connectedness and density of the regular part | 425 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.corollary_2_44`](../ANNS/ChapterIII/ConnectedRegularLocus.lean#L59) |
| [III.2.45](THEOREM_INDEX.md#iii-2-45) | Global irreducible components and connected components of the regular locus | 426 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Components.theorem_2_45`](../ANNS/ChapterIII/IrreducibleComponents.lean#L65) |
| [III.2.46](THEOREM_INDEX.md#iii-2-46) | Pure dimension of irreducible spaces and the branch criterion | 426 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_46`](../ANNS/ChapterIII/PureByBranches.lean#L67) |
| [III.2.47](THEOREM_INDEX.md#iii-2-47) | An irreducible nodal cubic with two local branches | 427 | — | [`ANNS.ChapterIII.ComplexGeometry.NodalCubic.example_2_47`](../ANNS/ChapterIII/CubicExample.lean#L42) |
| [III.2.48](THEOREM_INDEX.md#iii-2-48) | Upper semicontinuity of local dimension | 428 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.corollary_2_48`](../ANNS/ChapterIII/UpperLocalDimension.lean#L83) |
| [III.2.49](THEOREM_INDEX.md#iii-2-49) | The double line, crossing axes and a plane meeting a transverse line | 428 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Dimension.example_2_49`](../ANNS/ChapterIII/DimensionIllustrations.lean#L52) |
| [III.2.50](THEOREM_INDEX.md#iii-2-50) | Complex curves, complex surfaces and Riemann surfaces | 428 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_50`](../ANNS/ChapterIII/CurvesAndSurfaces.lean#L55) |
| [III.2.51](THEOREM_INDEX.md#iii-2-51) | Definition · Codimension, pure codimension and complex hypersurfaces | 429 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Codimension.definition_2_51`](../ANNS/ChapterIII/Hypersurfaces.lean#L46) |
| [III.2.52](THEOREM_INDEX.md#iii-2-52) | Analyticity of the singular locus and the Jacobian rank criterion | 429 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_52`](../ANNS/ChapterIII/SingularLocus.lean#L71) |
| [III.2.53](THEOREM_INDEX.md#iii-2-53) | Nonsingularity of the Fermat cubic | 430 | — | [`ANNS.ChapterIII.ComplexGeometry.Fermat.example_2_53`](../ANNS/ChapterIII/FermatCubic.lean#L50) |
| [III.2.54](THEOREM_INDEX.md#iii-2-54) | Dimension under a finite holomorphic map | 430 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.FiniteDimension.lemma_2_54`](../ANNS/ChapterIII/FiniteMapDimension.lean#L68) |
| [III.2.55](THEOREM_INDEX.md#iii-2-55) | Conditional · Real analytic triangulation compatible with analytic subsets | 431 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_55`](../ANNS/ChapterIII/AnalyticTriangulation.lean#L67) |
| [III.2.56](THEOREM_INDEX.md#iii-2-56) | Strong deformation retractions and integral homology from a given triangulation | 431 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.remark_2_56`](../ANNS/ChapterIII/AnalyticNeighborhood.lean#L43) |
| [III.2.57](THEOREM_INDEX.md#iii-2-57) | Conditional · Łojasiewicz gradient inequality | 432 | — | [`ANNS.ChapterIII.Gradient.theorem_2_57`](../ANNS/ChapterIII/GradientInequality.lean#L59) |
| [III.2.58](THEOREM_INDEX.md#iii-2-58) | Holomorphic vector bundles and locally free sheaves on reduced complex spaces | 432 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.SpaceBundle.proposition_2_58`](../ANNS/ChapterIII/SpaceBundleClasses.lean#L68) |
| [III.2.59](THEOREM_INDEX.md#iii-2-59) | Definition · Weil divisors, support, effectivity and restriction to open sets | 433 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Weil.definition_2_59`](../ANNS/ChapterIII/WeilDivisor.lean#L68) |
| [III.2.60](THEOREM_INDEX.md#iii-2-60) | Local equations of hypersurfaces and prime factors of branches | 433 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.LocalEquation.proposition_2_60`](../ANNS/ChapterIII/HypersurfaceEquation.lean#L56) |
| [III.2.61](THEOREM_INDEX.md#iii-2-61) | Definition · Order at a point, powers of the maximal ideal and total Taylor degree | 434 | — | [`ANNS.ChapterIII.VanishingOrder.definition_2_61`](../ANNS/ChapterIII/PointMultiplicity.lean#L40) |
| [III.2.62](THEOREM_INDEX.md#iii-2-62) | Definition · Order along an irreducible hypersurface and transverse multiplicity | 435 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Along.definition_2_62`](../ANNS/ChapterIII/HypersurfaceOrder.lean#L54) |
| [III.2.63](THEOREM_INDEX.md#iii-2-63) | Local square integrability with logarithmic weights on polydiscs and balls | 435 | 901 | [`ANNS.ChapterIII.WeightedIntegral.mini_exercise_2_63_i`](../ANNS/ChapterIII/WeightedPolydisc.lean#L58) |
| [III.2.64](THEOREM_INDEX.md#iii-2-64) | Definition · Meromorphic functions, divisors of zeros, principal divisors and poles | 436 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal.definition_2_64`](../ANNS/ChapterIII/PrincipalQuotient.lean#L57) |
| [III.2.65](THEOREM_INDEX.md#iii-2-65) | The line bundle and canonical section of a divisor | 437 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Twist.proposition_2_65`](../ANNS/ChapterIII/DivisorManifold.lean#L68) |
| [III.2.66](THEOREM_INDEX.md#iii-2-66) | A point on the projective line and the dual tautological bundle | 437 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.PointOnLine.example_2_66`](../ANNS/ChapterIII/ProjectivePointLine.lean#L61) |
| [III.2.67](THEOREM_INDEX.md#iii-2-67) | Definition · Cartier divisors, Weil divisors and the exact sequence of meromorphic units | 438 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.definition_2_67`](../ANNS/ChapterIII/CartierGluing.lean#L64) |
| [III.2.68](THEOREM_INDEX.md#iii-2-68) | A Weil divisor of Cartier index two on a quadratic cone | 438 | — | [`ANNS.ChapterIII.ComplexGeometry.QuadraticCone.example_2_68`](../ANNS/ChapterIII/ConeIndexTwo.lean#L63) |
| [III.2.69](THEOREM_INDEX.md#iii-2-69) | Definition · Normal crossings, simple normal crossings and proper modifications | 439 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Crossings.definition_2_69`](../ANNS/ChapterIII/NormalCrossings.lean#L58) |
| [III.2.70](THEOREM_INDEX.md#iii-2-70) | Definition · Pullback of a Cartier divisor | 440 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Cartier.Pullback.definition_2_70`](../ANNS/ChapterIII/DivisorPullExistence.lean#L50) |
| [III.2.71](THEOREM_INDEX.md#iii-2-71) | Conditional · Log resolution of a coherent ideal near a compact set | 441 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.theorem_2_71`](../ANNS/ChapterIII/PrincipalizationInput.lean#L85) |
| [III.2.72](THEOREM_INDEX.md#iii-2-72) | Conditional · Desingularization of reduced complex spaces | 442 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.remark_2_72`](../ANNS/ChapterIII/DesingularizationInput.lean#L59) |
| [III.2.73](THEOREM_INDEX.md#iii-2-73) | Resolving the cusp y² = x³ by three point blowups | 442 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.Cusp.example_2_73`](../ANNS/ChapterIII/CuspResolution.lean#L102) |
| [III.2.74](THEOREM_INDEX.md#iii-2-74) | Principalization of (x, y²) and its radical | 444 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Surface.FatPoint.example_2_74`](../ANNS/ChapterIII/FatPointResolution.lean#L96) |
| [III.2.75](THEOREM_INDEX.md#iii-2-75) | Definition · Pluriharmonic and antiholomorphic functions in charts | 444 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_75`](../ANNS/ChapterIII/PluriharmonicAtlas.lean#L66) |
| [III.2.76](THEOREM_INDEX.md#iii-2-76) | Two metrics distinguishing harmonicity from pluriharmonicity | 444 | — | [`ANNS.ChapterIII.Pluriharmonic.Metrics.example_2_76`](../ANNS/ChapterIII/ConformalComparison.lean#L63) |
| [III.2.77](THEOREM_INDEX.md#iii-2-77) | Local representation as the real part of a holomorphic function | 445 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_77`](../ANNS/ChapterIII/AtlasPluriharmonicSplit.lean#L82) |
| [III.2.78](THEOREM_INDEX.md#iii-2-78) | Exactness of ∂h and a global real-part representation | 445 | 901 | [`ANNS.ChapterIII.ComplexGeometry.Atlas.exercise_2_78_i`](../ANNS/ChapterIII/AtlasPrimitive.lean#L80) |
| [III.2.79](THEOREM_INDEX.md#iii-2-79) | Pluriharmonic functions on ℂ* and the logarithmic coefficient | 446 | 902 | [`ANNS.ChapterIII.Pluriharmonic.Punctured.exercise_2_79`](../ANNS/ChapterIII/PuncturedPlaneDecomposition.lean#L45) |
| [III.2.80](THEOREM_INDEX.md#iii-2-80) | Definition · Plurisubharmonicity on affine complex lines | 446 | — | [`ANNS.ChapterIII.Plurisubharmonic.Psh`](../ANNS/ChapterIII/PshAffineLines.lean#L35) |
| [III.2.81](THEOREM_INDEX.md#iii-2-81) | The complex Hessian criterion for C² functions | 446 | — | [`ANNS.ChapterIII.Plurisubharmonic.proposition_2_81`](../ANNS/ChapterIII/PshHessian.lean#L48) |
| [III.2.82](THEOREM_INDEX.md#iii-2-82) | Local integrability and the positive current criterion | 447 | — | [`ANNS.ChapterIII.Plurisubharmonic.Representation.proposition_2_82`](../ANNS/ChapterIII/WeakComparison.lean#L67) |
| [III.2.83](THEOREM_INDEX.md#iii-2-83) | Holomorphic pullback of plurisubharmonic functions | 448 | — | [`ANNS.ChapterIII.Plurisubharmonic.proposition_2_83`](../ANNS/ChapterIII/PshHolomorphicPull.lean#L26) |
| [III.2.84](THEOREM_INDEX.md#iii-2-84) | Testing pluriharmonicity with both signs | 448 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_84`](../ANNS/ChapterIII/PshAtlasSigns.lean#L36) |
| [III.2.85](THEOREM_INDEX.md#iii-2-85) | Definition · Strict plurisubharmonicity, convex composition and tube domains | 448 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_85`](../ANNS/ChapterIII/StrictTests.lean#L37) |
| [III.2.86](THEOREM_INDEX.md#iii-2-86) | Upper semicontinuous regularization of a supremum | 449 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.proposition_2_86`](../ANNS/ChapterIII/AtlasEnvelope.lean#L63) |
| [III.2.87](THEOREM_INDEX.md#iii-2-87) | Definition · Plurisubharmonic functions on complex spaces | 450 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.definition_2_87`](../ANNS/ChapterIII/PshDefinition.lean#L45) |
| [III.2.88](THEOREM_INDEX.md#iii-2-88) | Conditional · Fornæss–Narasimhan disk criterion | 450 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.theorem_2_88`](../ANNS/ChapterIII/DiskCriterionSingular.lean#L71) |
| [III.2.89](THEOREM_INDEX.md#iii-2-89) | Logarithm of a sum of squared moduli of holomorphic sections | 451 | 902 | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.mini_exercise_2_89`](../ANNS/ChapterIII/LogSectionPotentials.lean#L68) |
| [III.2.90](THEOREM_INDEX.md#iii-2-90) | Local maximum principle on complex spaces | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_90`](../ANNS/ChapterIII/ComplexSpacePeak.lean#L44) |
| [III.2.91](THEOREM_INDEX.md#iii-2-91) | Constancy on a compact connected complex space | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.lemma_2_91`](../ANNS/ChapterIII/ComplexSpacePeak.lean#L49) |
| [III.2.92](THEOREM_INDEX.md#iii-2-92) | A plane triple point where the two signs fail to give a pluriharmonic extension | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Potentials.question_2_92`](../ANNS/ChapterIII/NegativePluriharmonic.lean#L64) |
| [III.2.93](THEOREM_INDEX.md#iii-2-93) | Definition · Pluripolar, complete pluripolar and locally complete pluripolar sets | 451 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.definition_2_93`](../ANNS/ChapterIII/AnalyticPluripolar.lean#L61) |
| [III.2.94](THEOREM_INDEX.md#iii-2-94) | Removal of closed pluripolar sets and a crossing counterexample | 452 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.lemma_2_94`](../ANNS/ChapterIII/RemovePluripolar.lean#L43) |
| [III.2.95](THEOREM_INDEX.md#iii-2-95) | Connectedness after removing a closed pluripolar set | 453 | — | [`ANNS.ChapterIII.ComplexGeometry.Atlas.remark_2_95`](../ANNS/ChapterIII/PolarConnected.lean#L59) |
| [III.2.163](THEOREM_INDEX.md#iii-2-163) | Oka’s second coherence theorem on complex spaces | 507 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_163`](../ANNS/ChapterIII/ComplexSecondCoherence.lean#L54) |
| [III.2.164](THEOREM_INDEX.md#iii-2-164) | The quotient of ambient ideals and the inverse image sheaf | 507 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.IdealComparison.remark_2_164`](../ANNS/ChapterIII/IdealInverseImage.lean#L53) |
| [III.2.169](THEOREM_INDEX.md#iii-2-169) | Grauert’s direct image theorem for proper holomorphic maps | 509 | — | [`ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_169`](../ANNS/ChapterIII/ProperDirectImage.lean#L43) |
