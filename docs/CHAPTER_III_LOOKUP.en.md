# Chapter III by number

[日本語](CHAPTER_III_LOOKUP.md) · [All chapters](THEOREM_INDEX.md)

Select a number for the scope and a declaration for its source. Pages refer to the printed notes.
The headings summarize each topic. The Appendix column points to solutions.

Lean checked the proofs for 61 entries. The other 10 record definitions or conventions.
Check the match with the original statement separately.

The table covers III.1.1–45 in §1 and III.2.1–26 in §§2.1–2.3. See also the [formulas and text passages](CHAPTER_III_SUPPLEMENT.md). For III.1.37 only the mathematical content is included.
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
