# Chapter III · Complex analysis and geometry

[日本語](CHAPTER_III.ja.md) · [Numbered lookup](CHAPTER_III_LOOKUP.en.md) · [All chapters](../README.md)

The [numbered index](CHAPTER_III_LOOKUP.en.md) links to Lean declarations for **284 entries**. These cover the 45 items of §1, 207 items of §2, [29 of the 30 items of §3](#local-dynamics) and Exercises III.1–3. The [formula index](CHAPTER_III_SUPPLEMENT.md) distinguishes printed equations from numbered results.

## Inspect the hypotheses

Of the 209 items in §2, 168 have Lean-checked proofs, 39 are definitions or notation and two refer only to the notes. The main results included here require no external theorem from the [registry](ASSUMPTIONS.md). [III.2.55](#triangulations) constructs a compatible triangulation. [III.2.72](RESOLUTION.md) gives a locally finite resolution of every reduced complex space. The stronger natural-number ordering in the old premise `DesingularizationInput` has a counterexample.

```lean
import ANNS.ChapterIII.CurveProducts
import ANNS.ChapterIII.AffineDomains
import ANNS.ChapterIII.OpenConfigurations
import ANNS.ChapterIII.SmoothNeighborhoods
import ANNS.ChapterIII.CompactHomologyGeneral
import ANNS.ChapterIII.MarkedPrincipalizationInput
import ANNS.ChapterIII.SyncOrderedResolutionTheorem
import ANNS.ChapterIII.CupTriangulable
import ANNS.ChapterIII.WeierstrassMixedSystem
import ANNS.ChapterIII.TowerLocallyHypersurface
import ANNS.ChapterIII.SamuelCompactResolution
import ANNS.ChapterIII.CompactPartResolution
import ANNS.ChapterIII.LocalResolutionSNC
import ANNS.ChapterIII.NaturalTowerCounterexample
import ANNS.ChapterIII.StableStrategy

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check theorem_2_55_curves
#check remark_2_56_curves
#check analytic_pair_smooth
#check theorem_2_55_curve_power
#check theorem_2_55_open_configuration
#check complex_affine_arrangement
#check compact_homology_2_56
#check locally_contractible_subset
#check MixedPolynomialSystem.theorem_2_55
#check ANNS.ChapterIII.IntersectionCup.triangulable_of_pure
#check Marked.Synchronization.theorem_2_72_ordered
#check Marked.theorem_2_71
#check Marked.principalization_input
#check Marked.Samuel.compact_singular_resolution
#check Marked.CompactPart.finite_near
#check LocalBlowups.Compatible.log_singular
#check NaturalTower.Sheets.not_desingularizationInput
#check IdentityGluing.Neighbourhoods.connected_test
#check IdentityGluing.Neighbourhoods.locally_hypersurface_components
#check IdentityGluing.Neighbourhoods.mixed_components
#check Stationary.resolved_iff_settles
```

<a id="triangulations"></a>

### III.2.55–56 · Triangulations, neighborhoods and homology

**Start here for the statement on [p. 431](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=449).** Import `ANNS.ChapterIII.AnalyticNeighborhoodGlobal` and open `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry`. Let R be a pure-dimensional complex manifold, A an analytic subset of R, and B₁,…,Bₘ analytic subsets of A with its reduced structure.

- [`theorem_2_55_global`](../ANNS/ChapterIII/WeierstrassComplexGlobal.lean) gives a locally finite triangulation of R with A and every Bⱼ as subcomplexes. It induces the corresponding triangulation of A, finite if A is compact. R may be noncompact and A may be singular or empty.
- [`analytic_pair_global`](../ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean) gives arbitrarily small open neighborhoods of C **in A** that strongly deformation retract onto C, for any analytic subset C of A. Flat line bundles on C extend to the same neighborhood uniquely up to flat isomorphism. For compact A, `compact_homology_global` gives the homology conclusion of III.2.56.
- For the extension to a closed complex subspace cut out by a coherent ideal in R, import `ANNS.ChapterIII.WeierstrassClosedGlobal` and use [`theorem_2_55_closed_space`](../ANNS/ChapterIII/WeierstrassClosedGlobal.lean). This extension requires the specified ambient presentation.

The [real analytic proof](../ANNS/ChapterIII/WeierstrassGlobal.lean) handles a locally finite family of closed semianalytic sets. It triangulates compact pieces and fits the triangulations together using common subdivisions along their boundaries. Applying this to the real analytic zero sets gives `real_triangulation : RealTriangulation`.

**Homology and local contractibility.** If A is compact, [`compact_homology_2_56 h ha hc q`](../ANNS/ChapterIII/CompactHomologyGeneral.lean) gives finite generation of H_q(A, ℤ) for every q. Supply `h : IsComplexSpace R`, `ha : AnalyticSubset R A` and `hc : IsCompact A`. R and A may be singular. There are no assumptions of purity, reducedness or triangulability. Use `compact_homology_manifold` for a manifold ambient space or `finite_homology_space` for a compact complex space itself.

With no compactness assumption, `locally_contractible_space` and `locally_contractible_subset` say that every neighborhood of a point contains a smaller neighborhood whose inclusion into the original one is homotopic to a constant map. The proof uses the gradient inequality of III.2.57 to construct local retractions. A Mayer–Vietoris argument gives finite generation of the image of H_q(K, ℤ) → H_q(V, ℤ) for any compact K inside an open V of the complex space. See the [six examples](../Examples/ExampleCompactHomology.lean).

**Other constructions.** The following special cases and extensions have separate proofs. They include ambient spaces with singularities and give explicit constructions for products and arrangements.

- **R has local dimension at most one everywhere.** [`theorem_2_55_curves`](../ANNS/ChapterIII/CurveTriangulations.lean) triangulates R compatibly with A and a prescribed finite family of analytic subsets of A. There is no compactness, connectedness or reducedness assumption. Singular points and isolated points are allowed.
- **A has local dimension at most one everywhere.** [`remark_2_56_curves`](../ANNS/ChapterIII/CurveNeighborhoods.lean) gives all conclusions of III.2.56 on A. For each analytic subset C of the specified family the neighborhoods are neighborhoods of **C inside A**. The construction does not triangulate an arbitrary higher-dimensional R.
- **Finite powers of a curve.** [`theorem_2_55_curve_power`](../ANNS/ChapterIII/CurveProducts.lean) gives the full ambient conclusion of III.2.55 when R is identified homeomorphically with a finite power of a complex space of local dimension at most one, and A and the specified subsets of A become [coordinate loci](../ANNS/ChapterIII/CoordinateLoci.lean). These are closed sets determined by which coordinates agree and which belong to members of a locally finite family of analytic subsets of the curve. This includes partial diagonals and the locus of tuples with a repeated entry. The result does not cover arbitrary analytic subsets of a product.
- **Symmetric powers and configurations.** On [configuration spaces of curves](../Examples/CurveConfigurations.lean), one triangulation accommodates relatively closed loci specified by coordinate equalities and membership in given analytic subsets. [`theorem_2_55_open_configuration`](../ANNS/ChapterIII/OpenConfigurations.lean) allows arbitrary permutation-invariant open domains.
- **Affine arrangements.** For any open subset of a finite-dimensional complex vector space, [`complex_affine_arrangement`](../Examples/AffineDomains.lean) makes its intersections with finitely many complex affine subspaces subcomplexes of one triangulation. No general position or codimension restriction is required.
- **Polynomial systems.** On any open subset of ℂᵏ, [`MixedPolynomialSystem.theorem_2_55`](../ANNS/ChapterIII/WeierstrassMixedSystem.lean) triangulates the common zero set of a finite family of complex polynomials together with finitely many subsets cut out by further polynomial systems. See also the [finite-map construction](../ANNS/ChapterIII/AnalyticPolynomialArrangements.lean) for coordinate polynomials.

[`Neighborhoods`](../ANNS/ChapterIII/AnalyticNeighborhood.lean) means that inside any prescribed neighborhood of C in A one can find an open neighborhood N that strongly deformation retracts onto C. On this same N, every flat line bundle on C extends uniquely up to flat isomorphism, for structure group U(1), ℂˣ or any subgroup of ℂˣ.

| Goal | Declaration and hypotheses |
| --- | --- |
| A one-dimensional complex manifold as ambient space | `theorem_2_55_dimension_one` has the hypotheses of III.2.55 in dimension one. |
| Triangulate a complex curve | `complex_curve_triangulable` gives a triangulation. `complex_curve_subordinate` also respects a locally finite family of analytic subsets and puts each closed cell in a member of the given neighborhood cover. |
| A Riemann surface in mathlib | [`ANNS.ChapterIII.Triangulations.riemann_triangulable`](../ANNS/ChapterIII/RiemannSubordinate.lean) works for a Hausdorff second-countable complex manifold modeled on ℂ. |
| Triangulate A of local dimension at most one | `analytic_curve_triangulable` handles A alone. `intrinsic_triangulation_curves` includes a finite family on A. |
| Products and diagonals | `curve_products` allows different curve factors. For powers of one curve, `curve_power_cells` handles coordinate loci simultaneously, `curve_power_family` gives the finite-family statement and `curve_collision_cells` treats tuples with a repetition. See the [product examples](../Examples/CurveProducts.lean). |
| One analytic subset C of such an A | `analytic_pair_curves` gives neighborhoods in A. For compact A, `compact_homology_curves` gives finite generation. |
| Smooth pairs in any dimension | [`analytic_pair_smooth`](../ANNS/ChapterIII/SmoothNeighborhoods.lean) gives neighborhoods of C in A when A and C are smooth, each of pure dimension. Compactness is unnecessary. `smooth_neighborhoods` applies directly to A in R when R and A satisfy these smoothness and purity conditions. |
| Tubular neighborhoods | [`complex_tube`](../ANNS/ChapterIII/ComplexTube.lean) uses a pure-dimensional `Atlas` on a Hausdorff second-countable space and a pure-dimensional submanifold (`IsSubmanifold`). [`ANNS.ChapterIII.Triangulations.smooth_neighborhoods`](../ANNS/ChapterIII/NormalRetraction.lean) treats smooth embeddings of finite-dimensional real manifolds with Hausdorff, σ-compact ambient manifold. |

See the [curve examples](../Examples/CurveTriangulations.lean) and [smooth pairs](../Examples/SmoothNeighborhoods.lean). For a compact Hausdorff space, `ANNS.ChapterIII.FiniteHomology.locally_contractible` applies under local contractibility alone. The [smooth oriented cells for (202)–(203)](ASSUMPTIONS.md#smooth-oriented-triangulation) are constructed independently of the compatible triangulation in III.2.55.

### Principalization and resolution

**III.2.71 and (168).** [`Marked.theorem_2_71`](../ANNS/ChapterIII/MarkedLogResolution.lean) gives a log resolution of a coherent ideal near any compact set in a complex manifold. The ideal must be nonzero on every connected component. The equality in (168) holds for the ideal generated by the pullbacks, including multiplicities. The support of the resulting divisor together with the exceptional locus has simple normal crossings. [`Marked.principalization_input`](../ANNS/ChapterIII/MarkedPrincipalizationInput.lean) supplies the argument of earlier theorems taking `PrincipalizationInput`.

**III.2.72 · Any reduced complex space.** [`Marked.Synchronization.theorem_2_72_ordered`](../ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean) gives a proper modification from a complex manifold, isomorphic over the regular locus, with simple normal crossings over the singular locus. Over each relatively compact open set the same map factors into finitely many blowups with smooth closed centers. Their order comes from rational labels common to all restrictions. See [how to omit isomorphism stages](RESOLUTION.md#one-resolution-on-the-whole-space).

**III.2.72 · Compact components.** For a reduced complex space with each connected component of the singular locus compact, [`resolve_compact_components`](../Examples/LocalResolutionSeries.lean) gives a single resolution tower indexed by the natural numbers. The [counterexample surface](RESOLUTION.md#when-two-towers-are-needed) has a connected noncompact singular locus and requires two successive towers to obtain a smooth source.

**III.2.72 · Near a compact set.** For a reduced complex space, [`Marked.CompactPart.finite_near`](../Examples/CompactPartResolution.lean) gives a finite resolution and a log resolution on one open neighborhood of any given compact subset. The singular locus may be noncompact. See [local factorizations](../Examples/LocalResolutionFactors.lean) and [gluing](../Examples/LocalResolutionSNC.lean). The latter requires final maps compatible under restriction on a directed open cover. The [resolution guide](RESOLUTION.md) details the hypotheses and how to migrate earlier proofs.

**III.2.72 · Compact singular locus.** If the singular locus S of a reduced complex space R is compact, [`Marked.Samuel.compact_singular_resolution`](../Examples/SamuelCompactResolution.lean) gives a finite sequence of blowups from a smooth model, an isomorphism over the regular locus and a simple normal crossings inverse image of S. Compactness of R, isolated singularities and a global embedding are unnecessary. For earlier uses of the old input, see the [counterexample and migration guide](RESOLUTION.md).

**Local models.** [`mixed_components`](../ANNS/ChapterIII/TowerMixedComponents.lean) gives a resolution if **each** x in S satisfies at least one of these conditions.

1. The local dimension of R at x is at most one.
2. R has a normal crossings model near x.
3. The connected component of x in S is compact **and** R near x admits a closed embedding as a hypersurface in a complex manifold.

The choice can vary with x. Only the third case requires compactness, and only for the component containing x. There is no common ambient manifold requirement. The conclusion includes a proper modification from a smooth space, an isomorphism over the regular locus, a simple normal crossings inverse image of S and only finitely many nontrivial blowups over each relatively compact open set.

If each component of S is compact and `Marked.LocallyHypersurface R` holds, use [`locally_hypersurface_components`](../ANNS/ChapterIII/TowerLocallyHypersurface.lean). This includes infinitely many isolated hypersurface singularities. [`by_components`](../ANNS/ChapterIII/TowerComponentResolution.lean) reduces the problem of building a single tower indexed by the natural numbers to finding a resolution on a neighborhood of each whole component of S. Equivalently, [`connected_test`](../ANNS/ChapterIII/TowerConnectedTest.lean) lets one restrict the proof to open subspaces with **nonempty connected singular locus**. These [criteria](../Examples/LocalHypersurfaces.lean) still require the local resolutions.

**Finite stages for a noncompact singular locus.** [`Stationary.resolved_iff_settles`](../ANNS/ChapterIII/StablePersist.lean) uses one sequence of blowups with smooth closed centers over S. If it stabilizes near each compact subset of S with simple normal crossings inverse image, the limit gives a global resolution. The stage may depend on the compact set. See the [criterion](STATIONARY.md) and [examples](../Examples/ResolutionStages.lean) for how to extend a sequence. The counterexample shows that this criterion cannot apply to every reduced complex space.

**The hypersurface case.** If S is compact and a single neighborhood of S admits a closed embedding as a hypersurface in a complex manifold, [`Marked.hypersurface_near_2_72`](../ANNS/ChapterIII/MarkedHypersurfaceDropResolution.lean) gives a finite resolution. The singularities need not be isolated.

**Bounds for normal crossings.** [`Parallel.unlabelled_2_72`](../ANNS/ChapterIII/ParallelLocalModel.lean) gives a proper modification, an isomorphism over the regular locus and a simple normal crossings inverse image of the singular locus. Only finitely many stages are nontrivial over each relatively compact open set. If at most n + 1 branches meet at any point, [`bounded_2_72`](../ANNS/ChapterIII/LocalCrossingResolution.lean#L81) gives at most n blowups globally. A dimension bound of n gives the same conclusion via [`dimension_2_72`](../ANNS/ChapterIII/LocalCrossingConstant.lean#L102).

| ANNS | Lean | Guide (Japanese) |
| --- | --- | --- |
| III.2.71 | [Giraud’s lemma and local hypersurfaces of maximal contact](../Examples/MarkedContactTheorem.lean) | [Guide](MARKED_CONTACT_THEOREM.ja.md) |
| III.2.71 | [Controlled transforms and the test for admissible centers](../Examples/MarkedTransform.lean) | [Guide](MARKED_TRANSFORM.ja.md) |
| III.2.72 | [Compact singular locus](../Examples/SamuelCompactResolution.lean) · [Counterexample](../Examples/NaturalTowerCounterexample.lean) | [Scope](RESOLUTION.md) |
| III.2.72 | [Resolution of normal crossings on a space or near a given set](../Examples/ParallelResolution.lean) | [Guide](PARALLEL_RESOLUTION.ja.md) |
| III.2.72 | [Bounds on the number of blowups from branch count or dimension](../Examples/LocalBranchResolution.lean) | [Guide](LOCAL_BRANCH_RESOLUTION.ja.md) |
| III.2.72 | [Extending a finite resolution from a neighborhood of the singular locus](../Examples/NeighborhoodResolution.lean) | [Guide](NEIGHBORHOOD_RESOLUTION.ja.md) |
| III.2.71 | [Principalization in a coordinate chart and formula (168)](../Examples/MonomialSeparation.lean) | [Guide](MONOMIAL_SEPARATION.ja.md) |
| III.2.72 | [Universal blowups of locally finitely generated ideals](../ANNS/ChapterIII/BlowupGluingExistence.lean#L31) | [Guide](UNIVERSAL_BLOWUP.ja.md) |
| III.2.71 | [One blowup for an ideal with smooth support under a local multiplicity condition](../ANNS/ChapterIII/CenterIdealResult.lean#L51) | [Guide](SMOOTH_CENTER_GEOMETRY.ja.md) |
| III.2.100 | [Restriction of a positive closed current to a singular analytic subset](../ANNS/ChapterIII/RegularLocusWedge.lean#L89) | [Guide](INDUCED_RESTRICTION.ja.md) |
| III.2.71 | [Principalization on surfaces and formula (168)](../ANNS/ChapterIII/SurfaceLogResolution.lean#L38) | [Guide](SURFACE_RESOLUTION.ja.md) |
| III.2.72 | [Factoring the normalization of a reduced curve into point blowups](../ANNS/ChapterIII/CurveTowerResolution.lean#L48) | [Guide](CURVE_RESOLUTION_TOWER.ja.md) |
| III.2.96 | [Closedness of the integration current](../Examples/RegularStokesTheorem.lean) | [Guide](REGULAR_STOKES_THEOREM.ja.md) |
| III.2.98 | [Integration over Weil divisors](../Examples/RegularWeilCurrent.lean) | [Guide](REGULAR_WEIL_CURRENT.ja.md) |
| III.2.99 | [Lelong–Poincaré formula](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70) | [Guide](LELONG_POINCARE.ja.md) |
| III.2.103 | [Siu decomposition in arbitrary dimension](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) | [Guide](SIU_ANALYTICITY.ja.md) |
| III.2.139 | [Divisor currents and the first Chern class](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L54) | [Guide](DIVISOR_METRICS.ja.md) |
| III.2.71–72 | [Principalization on smooth curves and normalization of reduced curves](../Examples/CurvePrincipalization.lean) | [Guide](CURVE_PRINCIPALIZATION.ja.md) |
| III.2.176–179 | [Universal covers and functions on open Riemann surfaces](../Examples/OpenRiemannSurfaces.lean) | [Guide](OPEN_RIEMANN_SURFACES.ja.md) |
| III.2.176, 178 | [Koebe’s uniformization theorem and universal covers](../Examples/Uniformization.lean) | [Guide](UNIFORMIZATION.ja.md) |
| III.2.176 | [Riemann mapping theorem for plane domains](../Examples/RiemannMapping.lean) | [Guide](RIEMANN_MAPPING.ja.md) |
| III.2.88 | [Fornæss–Narasimhan disk criterion on complex spaces](../Examples/FornaessNarasimhan.lean) | [Guide](FORNAESS_NARASIMHAN.ja.md) |
| III.2.57 / (164) | [Łojasiewicz gradient inequality](../Examples/GradientWithoutResolution.lean) | [Guide](GRADIENT_WITHOUT_RESOLUTION.ja.md) |
| III.2.96 / (172) | [Integration over the regular locus](../Examples/RegularIntegration.lean) | [Guide](REGULAR_INTEGRATION.ja.md) |
| (202), (203) | [Intersection numbers and integral cup products](../Examples/IntegralIntersectionNumbers.lean) | [Guide](INTEGRAL_INTERSECTION_NUMBERS.ja.md) |
| III.2.132 | [Serre duality without compactness](../Examples/SerreDualityNoncompact.lean) | [Guide](SERRE_DUALITY_NONCOMPACT.ja.md) |
| III.Ex.3, III.2.53 | [Degree, adjunction and genus of plane curves](../Examples/SmoothPlaneCurves.lean) | [Guide](SMOOTH_PLANE_CURVES.ja.md) |
| III.2.113, 135 | [Hörmander estimates and Nadel vanishing](../Examples/MetricSmoothApproximation.lean) | [Guide](METRIC_SMOOTH_APPROXIMATION.ja.md) |
| III.2.103 | [Analyticity of Lelong level sets and Siu decomposition](../Examples/SiuAnalyticity.lean) | [Guide](SIU_ANALYTICITY.ja.md) |
| III.2.202 | [Toroidal groups and theta factors](../Examples/ToroidalGroups.lean) | [Guide](TOROIDAL_GROUPS.ja.md) |
| III.2.132 | [Serre duality and the strong topology](../Examples/SerreDualTopology.lean) | [Guide](SERRE_DUAL_TOPOLOGY.ja.md) |
| III.2.161 / (218) | [Čech and Dolbeault quotient topologies](../Examples/CountableLerayTopology.lean) | [Guide](COUNTABLE_LERAY_TOPOLOGY.ja.md) |
| III.2.176–178 | [Compact uniformization, positivity and projective embeddings](../Examples/CurvePositivity.lean) | [Guide](CURVE_POSITIVITY.ja.md) |
| III.2.178 | [Genus one and elliptic curves](../Examples/CurveElliptic.lean) | [Index formula](#curve-index) · [Guide](CURVE_ELLIPTIC.ja.md) |
| III.2.179 | [Runge approximation with prescribed pole sets](../Examples/RungeCurves.lean) | [Guide](RUNGE_CURVES.ja.md) |
| III.2.196 | [Exhaustions and the Lefschetz map on divisor complements](../Examples/OhsawaLefschetz.lean) | [Guide](OHSAWA_LEFSCHETZ.ja.md) |
| III.Ex.1 | [An obstruction to gluing holomorphic lifts](../Examples/EhresmannObstruction.lean) | [Guide](EHRESMANN_OBSTRUCTION.ja.md) |

**III.2.132** gives the two continuous surjections and the equivalence of six conditions for a holomorphic vector bundle on a second-countable Hausdorff complex manifold of pure dimension n. The result includes the top degree. `theorem_2_132_manifold` chooses the auxiliary metrics and exhaustion internally.

**Exercise III.3** proves that a smooth reduced projective plane curve of positive degree d is connected. Its canonical bundle is the restriction of O(d−3), and its genus is (d−1)(d−2)/2. The Fermat cubic in III.2.53 has genus one.

**III.2.202** concerns the suspension Mθ for irrational θ and ‖a‖ > 1. Every holomorphic line bundle on Mθ admits a theta factor if and only if (233) holds. For the intersection formula with the same number, look up `III.2.(202)`.

**Uniformization and genus**

- **III.2.176** classifies every simply connected Riemann surface as the projective line, the complex plane or the unit disk up to biholomorphism. In the noncompact case the proof constructs an injective meromorphic function with a simple pole and applies the [Riemann mapping theorem](RIEMANN_MAPPING.ja.md).
- **III.2.178** characterizes the three cases for the universal cover of a compact Riemann surface by genus zero, one or greater than one, respectively. `Uniformization.lemma_2_178_disk` gives both directions for the disk.
- **Around III.2.176–179**, [the examples](../Examples/OpenRiemannSurfaces.lean) classify surfaces covered by the complex plane. They also identify the Picard group of an open Riemann surface with its second integral cohomology group and prove the Mittag–Leffler theorem there. The Weierstrass theorem on prescribed zeros and Runge approximation are available on the plane.

[`CurveTypes.classification`](../ANNS/ChapterIII/CurveUniformizationCriterion.lean) proves all three equivalences **without using the canonical degree formula (219)**. Given a simply connected covering of $X$, it equips the cover with the lifted complex atlas. It also identifies $X$ itself as the projective line in genus zero or an elliptic curve in genus one. [Examples](../Examples/CurveUniformizationCriterion.lean)

```lean
import ANNS.ChapterIII.CurveUniformizationCriterion

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CurveTypes.classification
```

<a id="curve-metrics"></a>
## III.2.177 · Positive metrics on a curve and its canonical bundle

Start with a connected compact Riemann surface $X$, a covering map, and a biholomorphism from the covering surface to the disk. [`positive_original`](../ANNS/ChapterIII/PoincareOriginalCanonical.lean) descends the Poincaré metric to the canonical bundle $K_X$ in the original atlas. [`disk_reference`](../ANNS/ChapterIII/PoincareCurveDegree.lean) returns both positivity of the metric and $\deg K_X=2g-2>0$. [Examples](../Examples/PoincareCurvePositivity.lean)

For a line bundle of degree $d>0$, the [three model calculations](../Examples/CurveKodairaSystems.lean) give metrics with curvature $d$, $d/3$ and $d/(2g-2)$ times the reference curvature on the projective line, a plane cubic and a disk quotient, respectively. Each calculation uses the specified identification or cover. The general [degree criterion and projectivity result](../ANNS/ChapterIII/CurveKodairaSystems.lean) require no uniformization input.

To start with $X$ alone, use [`common_reference`](../ANNS/ChapterIII/CurveModelProjectivity.lean). Uniformization supplies a positive line bundle on $X$ of degree $1$ in genus zero, $3$ in genus one and $2g-2$ in higher genus. These are the pullback of the hyperplane bundle on the projective line, the hyperplane bundle from a plane cubic model and the canonical bundle, respectively. Powers of the chosen bundle give a projective embedding. [`via_uniformization`](../Examples/CurveModelProjectivity.lean) also shows that a holomorphic line bundle on $X$ admits a positive metric exactly when its degree is positive.

```lean
import ANNS.ChapterIII.PoincareCurveDegree
import ANNS.ChapterIII.CurveModelProjectivity

#check ANNS.ChapterIII.ComplexGeometry.PoincareDescent.disk_reference
#check ANNS.ChapterIII.ComplexGeometry.CurveUniformization.common_reference
#check ANNS.ChapterIII.ComplexGeometry.CurveUniformization.via_uniformization
```

<a id="curve-index"></a>
## III.2.178 · Zeros of a holomorphic one-form and the index sum

Let $X$ be a compact connected Riemann surface of genus $g$. Given a nonzero holomorphic one-form $\eta$ and a smooth Hermitian metric on the tangent bundle, [`canonical_index_formula`](../ANNS/ChapterIII/CanonicalIndexFormula.lean) constructs the real vector field $V$ from the metric dual of $\eta$. Its zeros are exactly those of $\eta$. A zero of order $m$ has [local index $-m$](../Examples/TangentMetricOrder.lean). Thus

$$
\sum_{x \in Z(\eta)} \operatorname{ind}_x(V)
= -\sum_{x \in Z(\eta)} \operatorname{ord}_x(\eta)
= -\deg K_X = 2-2g.
$$

The [zero divisor calculation](../Examples/CurveCoordinateSum.lean) gives the degree equality. The last step uses formula (219) for the canonical degree. This proof does not use the general Poincaré–Hopf theorem. If $g>1$, [`higher_genus`](../Examples/CanonicalIndexFormula.lean) also supplies the form and metric and proves that $V$ has a zero.

```lean
import ANNS.ChapterIII.CanonicalIndexFormula

open ANNS.ChapterIII.ComplexGeometry.CurveMetricDual

#check canonical_index_formula
#check higher_genus
```

For explicit models, see [the descent of $dz$ on a complex torus](../Examples/EllipticTypeDegree.lean) and [the vector field $\partial/\partial z$ on the projective line](../Examples/SphereCanonicalDegree.lean). The first gives $\deg K_X=0$. In the second, the vector field has a double zero at infinity, so the tangent bundle has degree $2$ and $\deg K_X=-2$.

<a id="local-dynamics"></a>

## Selected results in §3 · Local dynamics

Of 30 entries, 25 have Lean-checked proofs and three record definitions. The two remaining items are remarks. [III.3.6](#circle-conjugacy) covers the real analytic case, with the smooth case still outstanding. [III.3.25](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=598) links only to the notes.

| ANNS | Scope |
|---|---|
| [III.3.1](../ANNS/ChapterIII/CircleConvergents.lean)–[2](../ANNS/ChapterIII/CircleRotationHomeomorph.lean) | Continued fractions, best approximations, lifts of circle homeomorphisms and rotation numbers. |
| [III.3.3](../ANNS/ChapterIII/CircleDenjoy.lean)–[4](../ANNS/ChapterIII/CircleErgodic.lean) | For an orientation-preserving C² circle diffeomorphism of irrational rotation number, Denjoy conjugacy, uniform return along the convergent denominators and ergodicity for the Lebesgue measure class. |
| [III.3.5](#circle-conjugacy) | An orientation-preserving real analytic circle diffeomorphism with a quadratic irrational rotation number is analytically conjugate to a rotation. |
| [III.3.6](#circle-conjugacy) · Partial | The same conclusion holds for Diophantine rotation numbers. An analytic conjugacy gives the invariant curves in (248). The smooth case remains to be formalized. |
| [III.3.7](../ANNSUedaBridge/DynamicsMultiplier.lean)–[8](../ANNSUedaBridge/DynamicsBoettcher.lean) | Fixed point types and the Böttcher coordinate of a superattracting germ, unique for each allowed choice of derivative. |
| [III.3.9](../ANNSUeda/Suspension/Koenigs.lean#L36) | The sine function conjugates multiplication by 3 to $3w-4w^3$ near zero. The functional equation holds on the whole plane. |
| [III.3.10(i)](../ANNSUeda/Suspension/Koenigs.lean#L26) and [(ii)](../ANNSUedaBridge/DynamicsSiegel.lean) | Kœnigs linearization for a nonzero multiplier off the unit circle and Siegel linearization for a Diophantine rotation. Part (ii) uses [Siegel’s majorant theorem II.1.1](../Examples/Siegel.lean). |
| [III.3.11](#herman-global) | For irrational rotation numbers, the local analytic linearization criterion is Brjuno’s condition and the global one is Herman’s. Each criterion quantifies over all maps in the specified class. |
| [III.3.12](#brjuno-yoccoz) | For irrational $\theta$, the Brjuno condition (255) is equivalent both to linearizability of the quadratic and to linearizability of every holomorphic germ with the same multiplier. |
| [III.3.13](../ANNSUedaBridge/HermanIdentification.lean) | [Part (i)](#newton-siegel) gives a Newton proof of III.3.10(ii). In part (ii), [`remark_3_13_ii`](../ANNSUedaBridge/QuadraticTransfer.lean) takes a linearization of the quadratic and gives one for the specified germ. Part (iii) gives Herman’s proof by contraction under the lower bound $\lvert 1-\mu^n\rvert\ge c n^{-2}$, with $c>0$. |
| [III.3.14](../ANNSUedaBridge/SmallCyclesCremer.lean#L59) | A monic polynomial of degree $d\ge2$ fixing zero with irrational unit multiplier satisfying (256) for some $A>1$ has periodic orbits shrinking to zero with least periods tending to infinity. Its germ is not analytically linearizable. Its [normalized formal linearization](#cremer-series) has radius zero. |
| [III.3.15](../ANNSUedaBridge/SmallCyclesBaire.lean#L63) | For fixed $d,A$ as above, the irrational angles satisfying (256) form an uncountable dense $G_\delta$ set of [measure zero](#cremer-series). |
| [III.3.16](../ANNS/ChapterIII/MobiusInvolution.lean)–[17](../ANNS/ChapterIII/PerezCompactum.lean) | Linearization of a Möbius involution and definitions of admissible domains and Siegel compacta. |
| [III.3.18](#siegel-compacta) | Pérez-Marco’s theorem gives an invariant Siegel compactum meeting the boundary of any admissible domain, for every rotation angle. |
| [III.3.19](../ANNS/ChapterIII/PerezHausdorff.lean)–[21](../ANNS/ChapterIII/PerezExteriorEstimates.lean) | Hausdorff limits and invariant fillings. Given the exterior uniformization, the [external circle map](../ANNS/ChapterIII/PerezRotationDynamics.lean) extends holomorphically across the circle. Three estimates hold in the exterior annulus. |
| [III.3.22](../ANNS/ChapterIII/PerezAreaTheorem.lean) | All estimates in (264) for the exterior map in (263). The proof includes Grönwall’s area theorem and the [odd univalent map construction](../ANNS/ChapterIII/PerezOddBounds.lean). See also the [upper bound on the exterior map](../ANNS/ChapterIII/PerezLaurentUpper.lean) and the [normalized disk maps](../ANNS/ChapterIII/PerezOmitted.lean). |
| [III.3.23](#exterior-convergence) | The normalized exterior maps and their inverses converge locally uniformly, including at infinity in reciprocal coordinates. The conjugated maps extend and converge across the unit circle, and their rotation numbers converge modulo one. |
| [III.3.24](#siegel-compacta) | For a real quadratic irrational rotation number, the closure of a Siegel disk in the domain meets its boundary. |
| [III.3.26](../ANNS/ChapterIII/PerezLinearization.lean) | Given a Siegel compactum and an irrational rotation angle, linearizability is equivalent to the origin being in its interior. |
| [III.3.27](#siegel-compacta) | For an irrational rotation angle, zero is the only periodic point of each $K$ constructed in the proof of III.3.18. |
| [III.3.28](../ANNS/ChapterIII/PerezAngleLimits.lean)–[29](../ANNS/ChapterIII/PerezRotationLimits.lean) | Angular limits almost everywhere. The exterior harmonic measure defined by these boundary values has full support. |
| [III.3.30](#siegel-compacta) | For an irrational rotation angle and each $K$ constructed in III.3.18, boundary points with dense two-sided orbit form a dense $G_\delta$ of full exterior harmonic measure. |

<a id="siegel-compacta"></a>

### III.3.18, 24, 27 and 30 · Siegel compacta and their dynamics

Let $f$ fix zero with $f'(0)=e^{2\pi i\theta}$. An [admissible domain](../ANNS/ChapterIII/PerezCompactum.lean) $U$ is a bounded Jordan domain containing zero on whose closure both $f$ and its inverse branch are holomorphic. The [theorem in III.3.18](../ANNSUedaBridge/PerezInvariantCompactum.lean) produces a compact connected set $K$ with connected complement such that

$$
0\in K\subseteq\overline U,\qquad K\cap\partial U\ne\varnothing,\qquad f(K)=K=f^{-1}(K).
$$

Here $f^{-1}$ denotes the specified inverse branch. The angle $\theta$ may be rational. The [Lean examples](../Examples/PerezContact.lean) show how to use the theorem without supplying a boundary contact result.

For a real quadratic irrational $\theta$, [III.3.24](../ANNSUedaBridge/PerezBoundaryContact.lean) gives a Siegel disk inside $U$ whose closure meets $\partial U$. Filling the bounded holes of the closure gives a Siegel compactum. To compare its external rotation number with $\theta$ in (265), one first works on smaller closed disks in the linearizing coordinate and then passes to the limit by [III.3.23(ii)](#exterior-convergence).

The proof of III.3.18 [approximates the rotation angle by real quadratic irrationals](../ANNS/ChapterIII/PerezApproximation.lean) and takes a subsequence of the corresponding compacta that converges in Hausdorff distance. Filling the bounded holes in the limit gives $K$. The theorem [`compactum_with_disc_limit`](../ANNSUedaBridge/PerezConstructedCompactum.lean) supplies both $K$ and [`DiscLimit f U θ K`](../ANNSUedaBridge/PerezDiscLimitOrbits.lean), which records the existence of the approximating sequence.

**Which compacta are covered?** For irrational $\theta$, the statements of [III.3.27](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=600) and [III.3.30](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=602) in the notes concern **each $K$ constructed in the proof of III.3.18**. An earlier version of this guide mistakenly listed an extension to arbitrary Siegel compacta as necessary for III.3.30. That extension lies outside the two statements in the notes.

Passing to the limit in (265) gives [equation (266)](../ANNSUedaBridge/PerezComparison266.lean). The external rotation number equals $\theta$ modulo one. The proof `DiscLimit.external_angle` derives this comparison, so callers can use both results without supplying it.

- [`proposition_3_27`](../ANNSUedaBridge/PerezOnlyPeriodic.lean) identifies the periodic set $\{x\in K : f^q(x)=x\text{ for some }q\geq 1\}$ with $\{0\}$.
- [`theorem_3_30`](../ANNSUedaBridge/PerezDenseBoundary.lean) shows that the points whose two-sided orbit is dense in $\partial K$ form a dense $G_\delta$ of full exterior harmonic measure in $\partial K$. Choose any exterior conformal map and any representative of its angular boundary values almost everywhere with respect to normalized circle length. [`ExternalAngle.in_chart`](../ANNSUedaBridge/PerezAngleTransport.lean) transfers the comparison to this choice of chart.

The [first two examples](../Examples/PerezBoundaryDynamics.lean) apply the theorems individually. The third starts with the admissible domain, the multiplier condition and irrationality of $\theta$. It uses `dense_compactum` to construct $K$ and obtains both conclusions on that same set.

```lean
import ANNSUedaBridge.PerezInvariantCompactum
import ANNSUedaBridge.PerezBoundaryContact
import ANNSUedaBridge.PerezOnlyPeriodic
import ANNSUedaBridge.PerezDenseBoundary

#check ANNS.ChapterIII.Dynamics.Perez.theorem_3_18
#check ANNS.ChapterIII.Dynamics.Perez.proposition_3_24
#check ANNS.ChapterIII.Dynamics.Perez.proposition_3_27
#check ANNS.ChapterIII.Dynamics.Perez.theorem_3_30
```

**Which bounds can I use for an exterior map?** Let $h$ be as in (263), with $0\in K\subseteq\overline{B}(0,M)$. Write $a$ for the leading coefficient, $c=|a|$ and $b_m$ for the [coefficient of $z^{-m}$](../ANNS/ChapterIII/PerezOddLaurent.lean). The theorem `lemma_3_22` proves convergence of the series below and gives

$$
\frac{\operatorname{diam} K}{4}\le c\le M,\qquad |b_0|\le 2c,\qquad \sum_{m=1}^{\infty} m |b_m|^2\le c^2.
$$

```lean
import ANNS.ChapterIII.PerezAreaTheorem

open ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

#check lemma_3_22
#check laurent_remainder
```

For $|z|>1$, `laurent_remainder` gives $|h(z)-az-b_0|\le M\sqrt{-\log(1-|z|^{-2})}$. This is the opening estimate in the proof of III.3.23(i).

<a id="circle-conjugacy"></a>
### III.3.5–6 · Choosing a circle conjugacy theorem

Let $f$ be an orientation-preserving real analytic circle diffeomorphism with rotation number $\theta$ modulo $\mathbb{Z}$. Both [theorems](../ANNSUedaBridge/HermanCircleCases.lean) give an orientation-preserving real analytic $k$ satisfying $f(k(z))=k(e^{2\pi i\theta}z)$, together with holomorphic extensions of $k$ and $k^{-1}$.

- For [III.3.5](../Examples/HermanCircleCases.lean), supply an irrational $\theta$ and an integer polynomial of degree two that vanishes at $\theta$. The proof derives the Diophantine bound from Chapter I.
- For the analytic case of III.3.6, supply the Diophantine bound directly. It implies Herman’s condition, so [III.3.11](#herman-global) applies.

```lean
import ANNSUedaBridge.HermanCircleCases

open ANNS.ChapterIII.Dynamics

#check theorem_3_5
#check remark_3_6_analytic
```

<a id="herman-global"></a>
### III.3.11 · Brjuno and Herman criteria for analytic circle conjugacy

Fix a rotation number $\theta$ in turns. The criteria ask when **every** map in a specified class is analytically conjugate to $R_\theta$. An individual map can be linearizable even when the criterion fails. The rotation $R_\theta$ itself is an example.

- **Local.** Let $\theta$ be irrational and fix $r>0$. [`LocalOnStrip θ r`](../ANNSUedaBridge/ExteriorAnalytic.lean) means there is an $\varepsilon>0$ that works for every orientation-preserving circle homeomorphism with a degree-one lift of translation number $\theta$ extending holomorphically to $\lvert\operatorname{Im}z\rvert<r$. If the extension $F$ satisfies $\lvert F(z)-(z+\theta)\rvert<\varepsilon$ throughout the strip, the map is analytically conjugate to $R_\theta$. This uniform assertion is [equivalent to the Brjuno condition](../ANNSUedaBridge/HermanOptimalLocal.lean).
- **Global.** For any real $\theta$, [`GloballyLinearizable θ`](../ANNSUedaBridge/HermanGermCircle.lean) requires analytic conjugacy for every orientation-preserving real analytic circle diffeomorphism of rotation number $\theta$ modulo one, with no smallness restriction. This is [equivalent to Herman’s condition](../ANNSUedaBridge/HermanOptimalRational.lean). For a given map satisfying the hypotheses, [`remark_3_11_global`](../ANNSUedaBridge/HermanGlobal.lean) supplies the conjugacy and holomorphic extensions of both directions.

[`remark_3_11_optimal`](../ANNSUedaBridge/HermanOptimal.lean) combines the equivalences and both strict inclusions $\mathrm{Diophantine}\subsetneq\mathrm{Herman}\subsetneq\mathrm{Brjuno}$. The proof [constructs the inverse renormalization step](../ANNSUedaBridge/HermanAxisConstruction.lean). The criteria take no `InverseStep` or `QuadraticCompacta` hypothesis. [Examples](../Examples/HermanCriteria.lean)

```lean
import ANNSUedaBridge.HermanOptimal
import ANNSUedaBridge.WeldingLiftConclusion

open ANNS.ChapterIII.Dynamics

#check remark_3_11_local_iff
#check remark_3_11_global_class
#check remark_3_11_optimal
#check remark_3_11_smooth_rotation
```

**One rotation number, two different conclusions.** [`remark_3_11_smooth_rotation`](../ANNSUedaBridge/WeldingLiftConclusion.lean) gives a Brjuno angle $\theta$ outside the Herman class. Local linearization holds for every positive strip half-width. At the same angle there is a real analytic circle diffeomorphism smoothly conjugate to $R_\theta$ with smooth inverse, yet admitting no analytic conjugacy. See [the example](../Examples/WeldingRotationClass.lean) and the [separate example with no absolutely continuous conjugacy](../ANNSUedaBridge/SingularObstruction.lean). The general smooth case of [III.3.6](#circle-conjugacy) remains to be formalized.

For related proof steps, see [`global_tail_iff`](../Examples/HermanTrace.lean) on passing to a continued fraction tail, the [periodic orbit argument](../Examples/HermanCycle.lean) and [`ChartStep.inverse`](../Examples/HermanLeg.lean).

<a id="newton-siegel"></a>
### III.3.13(i) · Linearization by Newton iteration

For a holomorphic germ fixing zero with multiplier $e^{2\pi i\theta}$ and Diophantine $\theta$, [`remark_3_13_i`](../ANNSUedaBridge/NewtonSiegel.lean) gives a normalized linearization, unique as a germ. Rescaling supplies the initial smallness. Each correction controls both the loss of domain and the quadratic error. [Examples](../Examples/NewtonDisk.lean)

```lean
import ANNSUedaBridge.NewtonSiegel

#check ANNS.ChapterIII.Dynamics.remark_3_13_i
```

<a id="exterior-convergence"></a>

### III.3.23 · Convergence of exterior maps

**Part (i).** Suppose $K_n$ converge to $L$ in the Hausdorff metric. Each $K_n$ contains zero, lies in the closed disk of radius $M$ about zero and has diameter bounded below by a common $d>0$. Supply normalized exterior maps for $K_n$ and for the set obtained by filling the bounded holes of $L$. The normalization fixes the leading coefficient at infinity to be positive real.

[`lemma_3_23_i`](../ANNS/ChapterIII/PerezNormalizedExterior.lean) gives locally uniform convergence of the entire sequence on $\lvert z\rvert>1$. The inverses converge locally uniformly on the complement of the filled limit. At infinity the [reciprocal coordinates](../Examples/PerezNormalizedExterior.lean) give a common disk of radius $1/(M+1)$, with convergence at the center as well. Without the normalization, [`exterior_subsequence_onto`](../ANNS/ChapterIII/PerezExteriorOnto.lean) and [`exterior_inverse_locally_uniform`](../ANNS/ChapterIII/PerezInverseUniform.lean) give the corresponding subsequence results at finite points.

**Part (ii).** Keep the hypotheses of (i). Suppose the holomorphic maps $f_n$ converge locally uniformly to $f$ on a common open neighborhood of the filled limit. Assume that $f$ maps the filled limit onto itself and that, for all sufficiently large $n$, $K_n$ lies in that neighborhood and $f_n(K_n)=K_n$. Then the conjugates $h_n^{-1}\circ f_n\circ h_n$ in the exterior coordinates extend holomorphically across the unit circle to a common annulus $r^{-1}<\lvert z\rvert<r$, for some $r>1$ and all sufficiently large $n$. They converge locally uniformly there. On the circle this gives uniform convergence of the circle maps and convergence of their rotation numbers in $\mathbb R/\mathbb Z$.

Use [`common_annulus_exists`](../ANNSUedaBridge/PerezCommonContinuity.lean) to obtain the circle maps as well. If you already have representatives of the circle dynamics, use `lemma_3_23_ii` with those representatives.

```lean
import ANNSUedaBridge.PerezCommonContinuity

open ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

#check lemma_3_23_i
#check lemma_3_23_ii
#check common_annulus_exists
```

<a id="brjuno-yoccoz"></a>

### III.3.12 · Brjuno–Yoccoz criterion

For irrational $\theta$, [`Quadratic.brjuno_yoccoz`](../ANNSUedaBridge/BrjunoYoccoz.lean) says that $z \mapsto e^{2\pi i\theta}z + z^2$ is analytically linearizable at zero if and only if the Brjuno series $\sum_n \log(q_{n+1})/q_n$ converges. Here $q_n$ are the denominators of the continued fraction convergents. By `brjuno_iff_all` the same condition is equivalent to linearizability of every holomorphic germ fixing zero with this multiplier.

```lean
import ANNSUedaBridge.BrjunoYoccoz

open ANNS.ChapterIII.Dynamics

example {θ : ℝ} (h : Irrational θ) :
    Quadratic.Linearizable θ ↔ IsBrjuno θ :=
  Quadratic.brjuno_yoccoz h

#check remark_3_12_unconditional
#check brjuno_iff_all
```

For the converse, a linearization of the quadratic gives an [initial radius](../ANNSUedaBridge/CollarInitial.lean). Iterating renormalization gives convergence of a [series along the Gauss map](../ANNSUedaBridge/GaussSeries.lean), and [comparison of terms](../ANNSUedaBridge/GaussBrjuno.lean) yields (255). If you used [`remark_3_12 h bc`](../ANNSUedaBridge/QuadraticCriterion.lean), you can now use `remark_3_12_unconditional h` with just the proof of irrationality. The proof does not establish the separate quantitative estimate `Quadratic.FiniteEstimate θ`.

For inverse renormalization, [`straighten_cylinder`](../ANNSUedaBridge/CylinderStraightening.lean) constructs a homeomorphism compatible with translation by $A>0$ and gives the holomorphic coordinate property when both coefficients satisfy `Source A M` with $M\le 1/16$. For $A\ge 1$, [`Window.reconstruction`](../ANNSUedaBridge/CylinderFourier.lean) recovers a width-one window function from its Fourier series on a fundamental interval. [`Profile.patch`](../ANNSUedaBridge/CylinderKernel.lean) and [`Patch.source`](../ANNSUedaBridge/CylinderPeriodization.lean) control the coefficients after localization and periodization.

<a id="cremer-series"></a>
### III.3.14–15 · Divergence of the linearization and size of the parameter set

Let $P$ be a monic polynomial of degree $d\ge 2$ fixing zero with multiplier $e^{2\pi i\theta}$, where $\theta$ is irrational. Assume (256) for some $A>1$. [`proposition_3_14_formal`](../ANNSUedaBridge/CremerFormalConclusion.lean) gives a unique formal linearization tangent to the identity. The series and its formal inverse both have radius zero. At every nonzero point, [the terms of the linearizing series](../Examples/CremerFormal.lean) fail to tend to zero.

With $d$ and $A$ fixed, [`proposition_3_15_measure`](../ANNSUedaBridge/CremerMeasure.lean) identifies the irrational angles satisfying (256) as a dense $G_\delta$ set of Haar measure zero in $\mathbb R/\mathbb Z$. [Examples](../Examples/CremerMeasure.lean)

```lean
import ANNSUedaBridge.CremerFormalConclusion
import ANNSUedaBridge.CremerMeasure

#check ANNS.ChapterIII.Dynamics.proposition_3_14_formal
#check ANNS.ChapterIII.Dynamics.CremerMeasure.proposition_3_15_measure
```

### Petals and Abel coordinates

For the discussion after III.3.16, import [`ANNSUedaBridge.AbelBasin`](../ANNSUedaBridge/AbelBasin.lean). For a multiplier whose q-th power is one and a q-th iterate different from the identity germ, `equation_259` gives the parabolic expansion and `equation_261` constructs attracting and repelling petals with injective holomorphic Abel coordinates in an arbitrarily small neighborhood.

For an application, see [IV.7.4](../ANNSUedaBridge/FixedCremer.lean). A fixed pair $d,A$ suffices for an elliptic suspension with a formal linear model and no holomorphic tube. The [suspension guide](SUSPENSION.md) follows the holonomy and the normal line from (309) to the type calculation.

## Intersections, extension and approximation

```lean
import ANNS.ChapterIII

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve.proposition_2_141_integral
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.integral198_eq
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.transverse_count
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection.divisorPair
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.example_2_145
#check ANNS.ChapterIII.ComplexGeometry.DivisorMetric.CompactSupport.lemma_2_146
#check ANNS.ChapterIII.Hartogs.Figure.example_2_147
#check ANNS.ChapterIII.Nemirovski.theorem_2_191
#check ANNS.ChapterIII.Ohsawa.Hartogs.theorem_2_192
#check ANNS.ChapterIII.Ohsawa.Hartogs.exercise_from_192
#check ANNS.ChapterIII.Ohsawa.theorem_2_194
#check ANNS.ChapterIII.Ohsawa.lemma_2_195
#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction.exercise_3_i_closed
```

**Scope.** III.2.142 treats singular and reducible curves by normalization. The degree sum is independent of the resolution. The integral against the current in (198) equals the sum of degrees without a choice of triangulation. The alternative expression using periods in (199) takes the orientation data of III.2.141. Exercise III.3(i) supplies the adjunction formula used in the [genus calculation](SMOOTH_PLANE_CURVES.ja.md).

**Formulas (202) and (203).** The [intersection number](../Examples/IntegralIntersectionNumbers.lean) is a symmetric integer-valued multilinear pairing on the Picard group. The integral of the product of normalized curvature forms equals the evaluation of the ordinary integral cup product of first Chern classes on the fundamental cycle. On a compact Hausdorff complex manifold of pure dimension, [smooth oriented cells subordinate to any open cover](ASSUMPTIONS.md#smooth-oriented-triangulation) are supplied by `triangulable_of_pure b` for `b : A.Pure n`. Given such a triangulation, use `formula_202_ordinary` or `formula_203_ordinary` directly.

| ANNS | Lean examples | Guide (Japanese) |
| --- | --- | --- |
| III.2.141–144 | [Degree and the curvature integral](../Examples/CurveGeometricIntersection.lean) | [Guide](CURVE_GEOMETRIC_INTERSECTION.ja.md) |
| III.2.142 | [Normalization and resolution independence](../Examples/CurveResolutionComparison.lean) | [Guide](CURVE_RESOLUTION_COMPARISON.ja.md) |
| III.2.143–144 | [Transverse intersections with multiplicities](../Examples/SurfaceIntersections.lean) | [Guide](SURFACE_INTERSECTIONS.ja.md) |
| III.2.145 / III.Ex.3(i) | [Normal bundles and adjunction](../Examples/SurfaceAdjunction.lean) | [Guide](SURFACE_ADJUNCTION.ja.md) |
| III.2.146 | [Divisor currents and compact supports](../Examples/CompactDivisorPairing.lean) | [Guide](COMPACT_DIVISOR_PAIRING.ja.md) |
| III.2.147 | [Extension from a Hartogs figure and to a ball](../Examples/HartogsExtension.lean) | [Guide](HARTOGS_EXTENSION.ja.md) |
| III.2.191 | [Nemirovski’s theorem on Levi-flat boundaries](../Examples/NemirovskiBoundaryTheorem.lean) | [Guide](NEMIROVSKI.ja.md) |
| III.2.192 | [Ohsawa’s Hartogs-type extension theorem](../Examples/OhsawaHartogsTheorem.lean) | [Guide](OHSAWA_HARTOGS_THEOREM.ja.md) |
| III.2.193 | [A bounded potential and a top-degree estimate](../Examples/OhsawaHartogsEstimates.lean) | [Guide](OHSAWA_HARTOGS_ESTIMATES.ja.md) |
| III.2.194 | [Ohsawa’s Runge-type approximation](../Examples/OhsawaRungeTheorem.lean) | [Guide](OHSAWA_RUNGE.ja.md) |
| III.2.195 | [Weighted L² solutions on complete Kähler manifolds](../Examples/OhsawaEstimate.lean) | [Guide](OHSAWA_ESTIMATE.ja.md) |

## Kodaira embedding and line bundle cohomology

```lean
import ANNS.ChapterIII

#check ANNS.ChapterIII.ComplexGeometry.KodairaEmbedding.theorem_2_136
#check ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.theorem_2_135
#check ANNS.ChapterIII.UedaEstimate.Bundle.uniform_unique
#check ANNS.ChapterIII.FiberExpansion.Line.classification
#check ANNS.ChapterIII.FiberExpansion.Line.coeff_criterion
#check ANNS.ChapterIII.FiberExpansion.Line.asymptotic
#check ANNS.ChapterIII.FiberExpansion.Line.intermediate
#check ANNS.ChapterIII.FiberExpansion.Line.equation_246
```

**Kodaira embedding.** In [III.2.136](../Examples/KodairaEmbedding.lean), `theorem_2_136` characterizes positivity of a line bundle on a compact Hausdorff complex manifold by very ampleness of every sufficiently high power. Use `embedding_iff` if sections of a single positive power give a holomorphic embedding. The converse `kodaira_converse` only requires a holomorphic immersion.

**Nadel’s theorems.** Coherence in III.2.134 and vanishing in III.2.135 require no external regularization theorem. For the latter, `MetricRegularization.nadel` uses the [approximation proved for III.2.113](METRIC_SMOOTH_APPROXIMATION.ja.md) to obtain vanishing in all positive degrees with the multiplier ideal.

**Cohomology on bundle domains.** [III.2.205](../Examples/FlatFiberFunctions.lean) classifies holomorphic functions on the total space, its complement of the zero section, and the disc and punctured disc bundles. For III.2.206 start with an H¹ class represented on the given Čech cover. On disc and punctured disc bundles, `class_disc` tests vanishing after restriction to 0 < s ≤ αr. The [example](../Examples/FlatFiberVanishing.lean) uses 0 < s < αr as in the notes.

The coordinate cover is Leray, so [`coeff_criterion`](../Examples/FlatFiberLimits.lean) applies to every H¹ class. With a finite good cover, `asymptotic` in III.2.207 gives a class that survives every restriction to a smaller radius when α = 0. For 0 < α < 1 the example in `intermediate` (III.2.208) vanishes precisely for s ≤ αr. Wherever these classes survive, H¹ is non-Hausdorff and infinite-dimensional.

[Formula (246) in III.2.209](../Examples/FlatFiberTensor.lean) is available as `equation_246` in `ANNS.ChapterIII.FiberExpansion.Line`. For finite order over an elliptic curve it identifies the tensor product of H¹ on the base and holomorphic functions on the power image with H¹ on the bundle domain. Pullback and multiplication give a topological linear isomorphism. The forward and inverse maps commute with restriction by `equation_246_restrict` and `equation_246_symm_restrict`. Use `lattice_product` for a given lattice.

| III.2 | Lean examples | Japanese guide |
| --- | --- | --- |
| 121–122, 166, 173–174 | [Fréchet topology, Čech shrinking and finiteness](../Examples/CoherentTopology.lean) | [Guide](COHERENT_TOPOLOGY.ja.md) |
| 127–129 | [Hodge numbers of curves and projective spaces, Hopf surfaces](../Examples/HodgeExamples.lean) | [Guide](HODGE_EXAMPLES.ja.md) |
| 130 | [Uniqueness of a unitary flat structure](../Examples/FlatLineUniqueness.lean) | [Guide](FLAT_LINE_UNIQUENESS.ja.md) |
| 131 | [Flatness and the real first Chern class](../Examples/FlatLineCriterion.lean) | [Guide](FLAT_LINE_CRITERION.ja.md) |
| 132 | [Serre duality with supports](../Examples/SerreWithSupports.lean) | [Guide](SERRE_WITH_SUPPORTS.ja.md) |
| 133 | [Multiplier ideals](../Examples/MultiplierIdeals.lean) | [Guide](MULTIPLIER_IDEALS.ja.md) |
| 134 | [Nadel coherence](../Examples/NadelCoherence.lean) | [Guide](NADEL_COHERENCE.ja.md) |
| 134 | [Coherence on complex manifolds](../Examples/NadelManifold.lean) | [Guide](NADEL_MANIFOLD.ja.md) |
| 135 | [Nadel vanishing](../Examples/NadelTheorem.lean) | [Guide](NADEL_VANISHING.ja.md) |
| 136 | [Jet and two-point interpolation in (191)](../Examples/KodairaInterpolation.lean) | [Guide](KODAIRA_INTERPOLATION.ja.md) |
| 136 | [Uniform interpolation for high powers](../Examples/KodairaUniformInterpolation.lean) | [Guide](KODAIRA_UNIFORM_INTERPOLATION.ja.md) |
| 136 | [Kodaira embedding and the converse](../Examples/KodairaEmbedding.lean) | [Guide](KODAIRA_EMBEDDING.ja.md) |
| 137 | [Exponential sequence and Pic⁰](../Examples/PicardExponential.lean) | [Guide](PICARD_EXPONENTIAL.ja.md) |
| 138 | [The Picard torus on a compact Kähler manifold](../Examples/PicardTorus.lean) | [Guide](PICARD_TORUS.ja.md) |
| 139–140 | [Divisor currents and singular metrics](../Examples/DivisorMetrics.lean) | [Guide](DIVISOR_METRICS.ja.md) |
| 141 | [The degree map on compact Riemann surfaces](../Examples/CurveDegree.lean) | [Guide](CURVE_DEGREE.ja.md) |
| 148–149 | [The boundary Levi form and analytic discs](../Examples/LeviBoundaryDiscs.lean) | [Guide](LEVI_BOUNDARY_DISCS.ja.md) |
| 150–154 | [q-convexity and completeness](../Examples/QConvexSpaces.lean) | [Guide](Q_CONVEX_SPACES.ja.md) |
| 181–183, 187–188 | [Holomorphic convexity and reduction](../Examples/ConvexSpaces.lean) | [Guide](CONVEX_SPACES.ja.md) |
| 155–157, 165 | [Stein spaces and Cartan A and B](../Examples/SteinVanishing.lean) | [Guide](STEIN_VANISHING.ja.md) |
| 158–160, 175 | [Bumping and finiteness at strongly pseudoconvex boundaries](../Examples/StrongBoundaries.lean) | [Guide](STRONG_BOUNDARIES.ja.md) |
| 162 | [Pseudoconvexity and domains of holomorphy](../Examples/LeviEquivalences.lean) | [Guide](LEVI_EQUIVALENCES.ja.md) |
| 167–172 | [Normalization, Stein factorization, Remmert and Chow](../Examples/NormalizationAndImages.lean) | [Guide](NORMALIZATION_AND_IMAGES.ja.md) |
| 183–188 | [Contractions, Grauert’s criterion and Rossi’s theorem](../Examples/ExceptionalSets.lean) | [Guide](EXCEPTIONAL_SETS.ja.md) |
| 189–190, 197 | [Dense leaves and Grauert’s example](../Examples/LeviFlatExamples.lean) | [Guide](LEVI_FLAT_EXAMPLES.ja.md) |
| 198–200 | [Rotation difference and Laurent expansion](../Examples/KazamaCalculations.lean) | [Guide](KAZAMA_CALCULATIONS.ja.md) |
| 198–203 | [Kazama’s theorem and structure sheaf cohomology](../Examples/KazamaComparison.lean) | [Guide](KAZAMA_COMPARISON.ja.md) |
| 203 | [Unitary flatness on a punctured suspension](../Examples/PuncturedFlatness.lean) | [Guide](PUNCTURED_FLATNESS.ja.md) |
| 204 | [Ueda’s uniform estimate (237)](../Examples/UedaEstimate.lean) | [Guide](UEDA_ESTIMATE.ja.md) |
| 205 | [Holomorphic functions on four bundle domains](../Examples/FlatFiberFunctions.lean) | [Guide](FLAT_FIBER_FUNCTIONS.ja.md) |
| 206 | [Vanishing tested by Laurent coefficients](../Examples/FlatFiberVanishing.lean) | [Guide](FLAT_FIBER_VANISHING.ja.md) |
| 206–208 | [Critical radius and non-Hausdorff cohomology](../Examples/FlatFiberLimits.lean) | [Guide](FLAT_FIBER_LIMITS.ja.md) |
| 209 | [Cohomology in finite order](../Examples/FlatFiberPeriods.lean) | [Guide](FLAT_FIBER_PERIODS.ja.md) |
| 209 | [Tensor product formula (246) and restriction](../Examples/FlatFiberTensor.lean) | [Guide](FLAT_FIBER_TENSOR.ja.md) |
| (197), (219), (220) | [Exercise III.2 and Riemann–Roch](../Examples/CurveRiemannRoch.lean) | [Guide](CURVE_RIEMANN_ROCH.ja.md) |

## Serre duality on compact complex manifolds

[III.2.121, p. 473](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=491) has two parts. For a finite locally free sheaf $E$ on a compact Hausdorff complex manifold $X$, the cohomology groups of II.3.61 are finite-dimensional and Hausdorff in all degrees. Both the dimension of the manifold and the rank of the sheaf may vary between components.

For duality, assume $X$ has pure dimension $n$ and $0 \le q \le n$. The rank of $E$ may still vary. `Serre.duality` identifies $H^q(X,E)$ with the strong dual of $H^{n-q}(X,\Omega^n \otimes E^*)$ by a continuous complex-linear isomorphism. The pairing is the sum of integrals of closed representatives over the clopen sets of constant rank. No Kähler metric is required.

```lean
import ANNS.ChapterIII.CompactSerreDuality

open ANNS.ChapterIII.ComplexGeometry

#check Serre.lemma_2_121_i
#check Serre.duality
#check Serre.duality_class
#check Serre.representatives
```

To check the [examples](../Examples/CompactSerreDuality.lean), run these commands in the repository root.

```sh
lake build ANNS.ChapterIII.CompactSerreDuality
lake env lean Examples/CompactSerreDuality.lean
```

## Currents, L² estimates and cohomology

| ANNS | Result and scope | Lean examples |
| --- | --- | --- |
| III.2.96–99 | Integration on the regular locus, currents of Weil divisors and the Lelong–Poincaré formula | [Formula (172)](../Examples/RegularIntegration.lean) · [Closedness](../Examples/RegularStokesTheorem.lean) · [Divisors](../Examples/RegularWeilCurrent.lean) · [Formula](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70) |
| III.2.100–104 | Pullback by local potentials, Lelong numbers and decomposition of positive closed (1,1)-currents | [Restriction](../Examples/InducedRestriction.lean) · [Pullback](../Examples/PullbackByPotentials.lean) · [Lelong numbers](../Examples/LelongNumbers.lean) · [Siu decomposition](../Examples/SiuPotentialComparison.lean) |
| III.2.105–113 | The Bochner–Kodaira–Nakano identity, L² solutions of the ∂̄ equation and estimates for singular metrics | [Identity](../Examples/BochnerKodairaNakano.lean) · [Complete Kähler case](../Examples/CompleteKahlerL2.lean) · [Estimate (187)](../Examples/SingularHormander.lean) |
| III.2.114–118 | Dolbeault resolutions for forms and currents, comparison with sheaf cohomology with and without compact supports, and local potentials | [Local exactness](../Examples/DolbeaultGrothendieck.lean) · [Comparison](../Examples/DolbeaultComparison.lean) · [Potentials](../Examples/OneOnePotentials.lean) |
| III.2.119–121 | Kodaira vanishing, harmonic representatives on a compact Hermitian manifold and Serre duality | [Kodaira](../Examples/Kodaira.lean) · [Hodge theory](../Examples/DolbeaultHodge.lean) · [Duality](../Examples/CompactSerreDuality.lean) |
| III.2.123–126 | Unitary flat structures, Kähler identities, the ∂∂̄ lemma and canonical Hodge decomposition | [Flat bundles](../Examples/UnitaryFlatBundles.lean) · [Identities](../Examples/UnitaryHodgeTheory.lean) · [∂∂̄ lemma](../Examples/CompactKahlerDoubleLemma.lean) · [Decomposition](../Examples/FlatHodgeDecomposition.lean) |

In **III.2.126**, for a fixed unitary flat structure on a compact Kähler manifold of pure dimension, the decomposition is independent of the Kähler metric. With scalar coefficients, the results include evenness of odd Betti numbers and nonvanishing of the powers of the Kähler class through the top degree on a nonempty manifold.

<a id="integration-current"></a>

### Integration over the regular locus and applications

- **III.2.96** treats a closed analytic subset of pure dimension p in a complex manifold of pure dimension n, with 0 ≤ p ≤ n. [Formula (172)](../Examples/RegularIntegration.lean) integrates over its regular locus and converges absolutely. Estimates for derivatives of cutoff functions near singular points give [closedness](../Examples/RegularStokesTheorem.lean). The formula determines the current uniquely.
- **III.2.98 and 99** construct [a unique additive map](../Examples/RegularWeilCurrent.lean) from Weil divisors to currents of integration. For a holomorphic function that is not identically zero on any connected component, [`theorem_2_99_direct`](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70) proves the Lelong–Poincaré formula (173) for the current of its zero divisor.
- **III.2.103** gives [analyticity of the upper level sets of Lelong numbers](SIU_ANALYTICITY.ja.md) and a unique Siu decomposition for every positive closed (1,1)-current. Use [`theorem_2_103_direct`](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) in any positive complex dimension. The series in [formula (175)](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L44) converges absolutely on each test form.
- **III.2.139** identifies the class of the divisor current with the image of the real first Chern class of its associated line bundle. Use [`lemma_2_139_direct`](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L54) for the comparison and [formula (195)](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L47) for the local expression in terms of curvature and a logarithmic correction.
- **III.2.113** treats a singular line bundle metric with a continuous positive lower bound on curvature on a Kähler manifold with a smooth plurisubharmonic exhaustion. Given weak closedness and both integrability conditions, [`estimate_187`](../Examples/MetricSmoothApproximation.lean) gives a weak solution in positive degree with estimate (187).

**Migrating the definition of integration currents.** The field `Integration.IsIntegral.formula` now gives analyticity, pure dimension and formula (172). It no longer provides a `Source`. Use `IsIntegral.toRegular` for calculations on the regular locus and `IsIntegral.of_regular` to convert back. [The equivalence](../ANNS/ChapterIII/AnalyticIntegral.lean#L77) holds without resolution of singularities. If you supply a proper smooth model separately, `IsIntegral.eq_current` compares with the integral on that model.

## Pluriharmonic and plurisubharmonic functions

[III.2.88](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=468) characterizes plurisubharmonicity of an upper semicontinuous function with values in ℝ ∪ {−∞} by subharmonicity of all pullbacks along holomorphic maps from the unit disk. The [Fornæss–Narasimhan disk criterion](../Examples/FornaessNarasimhan.lean) applies to singular and nonreduced complex spaces without additional theorem inputs.

In the [constancy example for compact connected spaces](../Examples/Potentials.lean), `DiskExtension.singular_disk_input` supplies the argument `fn`. Alternatively use `DiskExtension.theorem_2_88` to deduce plurisubharmonicity and then apply III.2.91.

```sh
lake build ANNS.ChapterIII.FornaessNarasimhan ANNS.ChapterIII.ComplexMaximumPrinciple
lake env lean Examples/FornaessNarasimhan.lean
lake env lean Examples/Potentials.lean
python3 scripts/lookup.py III.2.88 --lean --match DiskExtension.theorem_2_88
python3 scripts/lookup.py 'III.2.(169)' --lean --match formula_169
```

| ANNS | Result and scope | Examples |
| --- | --- | --- |
| III.2.73–74, (169) | Three point blowups resolve the cusp $y^2=x^3$ with exceptional coefficients 2, 3 and 6. The ideal $(x,y^2)$ requires two point blowups, its radical only one. | [Cusp](../Examples/CuspBlowups.lean) · [Fat point](../Examples/FatPointBlowups.lean) |
| III.2.75–79, (170) | A pluriharmonic function splits locally. On ℂ* the period determines the unique logarithmic coefficient in the global decomposition. | [Local theory](../Examples/PluriharmonicFunctions.lean) · [Obstruction](../Examples/PluriharmonicObstruction.lean) |
| III.2.80–84, (171) | Affine disks test plurisubharmonicity. In positive dimension a semipositive $i∂∂̄$ current characterizes the unique plurisubharmonic representative of a locally integrable real function. | [Line test](../Examples/PlurisubharmonicFunctions.lean) · [Currents](../Examples/PlurisubharmonicCurrents.lean) |
| III.2.85–86 | Strict plurisubharmonicity admits a perturbation test. A locally uniformly bounded above family has a plurisubharmonic upper envelope after regularization. | [Strictness](../Examples/StrictPlurisubharmonic.lean) · [Envelopes](../Examples/UpperEnvelopes.lean) |
| III.2.87–89 | Local extensions are independent of the embedding. A logarithm of a sum of squared moduli may take the value −∞. | [Spaces](../Examples/ComplexSpacePotentials.lean) · [Disk criterion](../Examples/FornaessNarasimhan.lean) · [Local criterion](../Examples/HolomorphicDiskCriterion.lean) · [Logarithms](../Examples/LogarithmicPoles.lean) |
| III.2.90–91 | The maximum principle and constancy | [Examples](../Examples/ComplexMaximumPrinciple.lean) |
| III.2.93–95 | On a manifold, local upper bounds characterize plurisubharmonic extension across a closed pluripolar set. Removing such a set preserves connectedness. | [Pluripolar sets](../Examples/PluripolarSets.lean) · [Removal](../Examples/PluripolarRemoval.lean) |

Use parentheses to distinguish [formula (169)](CHAPTER_III_SUPPLEMENT.md) on the cusp from [III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean) on Grauert’s direct image theorem.

## Divisors and resolution of singularities

The [combined example](../Examples/DivisorResolution.lean) covers divisors, pullbacks and resolution. To try the quadratic cone alone, run the first two commands.

```sh
lake build ANNS.ChapterIII.QuadraticCone
lake env lean Examples/QuadraticCone.lean
python3 scripts/lookup.py III.2.68 --lean --match index_two
python3 scripts/lookup.py 'III.2.(168)' --lean --match formula_168
```

| Item | Result and scope | Examples |
| --- | --- | --- |
| III.2.65 and (165) | Reciprocals of local equations give frames for the invertible sheaf and coordinates for the canonical meromorphic section. On manifolds the construction recovers the line bundle and zero multiplicities. | [DivisorLines](../Examples/DivisorLines.lean) |
| III.2.66 | The bundle of the point `[0:1]` on the projective line is dual to the tautological line bundle. | [ProjectivePoint](../Examples/ProjectivePoint.lean) |
| III.2.67 | The meromorphic stalk is the total quotient ring. The short exact sequence of sheaves of units also works on nonreduced spaces. | [CartierExact](../Examples/CartierExact.lean) |
| III.2.68 | On `xy = z²` the specified prime divisor `D` satisfies `div(x) = 2D`. Near the vertex, `mD` comes from a Cartier divisor exactly when `m` is even. | [QuadraticCone](../Examples/QuadraticCone.lean) |
| III.2.69 | The nodal projective cubic has normal crossings. Its singular global component prevents simple normal crossings. | [SimpleNormalCrossings](../Examples/SimpleNormalCrossings.lean) · [ProperModifications](../Examples/ProperModifications.lean) |
| III.2.70 | A Cartier divisor pulls back uniquely if at each point there is a local presentation whose numerator and denominator are non-zero-divisors before and after pullback. | [DivisorPullback](../Examples/DivisorPullback.lean) |
| (166)–(167) | On a point blowup the order of the local equation gives the exceptional multiplicity. The examples distinguish strict and total transforms and give pushforward on the specified group of divisors. | [PointTransforms](../Examples/PointTransforms.lean) · [StrictTransforms](../Examples/StrictTransforms.lean) |

### Scope of principalization and resolution

- **III.2.71.** The [general result near a compact set](ASSUMPTIONS.md#local-principalization) constructs a finite sequence of blowups with smooth closed centers. If the ideal has compact support, `Marked.compact_support` works on the entire manifold. On a [smooth curve](../Examples/CurvePrincipalization.lean), the identity map suffices.
- **On surfaces**, [`surface_2_71`](../ANNS/ChapterIII/SurfaceLogResolution.lean#L38) constructs a log resolution near a compact set K by finitely many point blowups. The ambient dimension must be two only where K meets the support of I. The proof gives simple normal crossings including the exceptional locus and the unique effective Cartier divisor in formula (168). [`surface_168`](../ANNS/ChapterIII/SurfaceSequenceNear.lean#L68) constructs the divisor defining the extended ideal under the weaker dimension condition at the nonprincipal points in K.
- **Universal blowup.** On a reduced complex space, [`existence`](../ANNS/ChapterIII/BlowupGluingExistence.lean#L31) constructs the blowup of a locally finitely generated ideal as a proper modification if the ideal is the unit ideal on a dense open set. The [examples](../Examples/UniversalBlowup.lean) include a step along a prescribed smooth center in the singular locus. General desingularization still requires a choice of centers and local finiteness.
- **Smooth centers.** Blowing up a complex manifold along a smooth closed center with dense complement gives a manifold. The inverse image of the center is smooth. For the ideal I above, let S denote its support. Suppose S is smooth at each point of K ∩ S and [`RegularCenter.Test`](SMOOTH_CENTER_GEOMETRY.ja.md) holds there for some multiplicity m that may vary with the point. Then [`smooth_2_71`](../ANNS/ChapterIII/CenterIdealResult.lean#L51) gives a log resolution near K by one blowup, including the unique effective Cartier divisor with simple normal crossings in (168). The ambient dimension is unrestricted and K need not be compact. See the [examples for radical ideals](../Examples/SmoothCenterGeometry.lean).
- **Monomial principalization.** Let I be a locally finitely generated ideal sheaf on a complex manifold and D a finite labelled family with simple normal crossings. In `Presented I D w`, each row of w gives a product of powers of the vanishing ideals of the members of D. The same finite nonempty table of nonnegative exponents must generate I at every stalk. Then `Presented.resolve` gives a global log resolution. For any set K, [`monomial_2_71`](../ANNS/ChapterIII/MonomialPullResolution.lean#L87) also gives the unique effective Cartier divisor in (168) near K. Neither compactness nor pure dimension is required. By `Presented.uniform`, one length works on every open restriction if empty centers are allowed. See the [hypotheses](MONOMIAL_PRINCIPALIZATION.ja.md) and [examples](../Examples/MonomialPrincipalization.lean). Use `import ANNS.ChapterIII.MonomialPullResolution` for `ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.monomial_2_71`.
- **A monomial presentation along a set.** For [`chart_2_71`](../ANNS/ChapterIII/MonomialSystemLocal.lean#L86), fix one coordinate chart containing K and a nonempty family of coordinate monomials. Suppose they generate the stalk of the locally finitely generated ideal at every point of K. One obtains a log resolution and (168) on an open neighborhood of K. The family of monomials may be infinite. See the [examples](../Examples/MonomialSeparation.lean).
- **III.2.72.** The [global resolution](RESOLUTION.md) restricts to a finite log resolution near each compact set. For a construction using already chosen local maps, verify compatibility under restriction before applying the gluing theorem.
- **For reduced curves**, [`normalization_tower`](../ANNS/ChapterIII/CurveTowerResolution.lean#L48) factors the given normalization map into a locally finite tower of point blowups. It applies to every reduced complex space of local dimension at most one. The normalization is an isomorphism over the regular locus and the inverse image of the singular locus has simple normal crossings. Only finitely many stages act nontrivially over each relatively compact open set. A compact singular locus gives a finite sequence globally.
- **Normal crossings.** The [construction above](PARALLEL_RESOLUTION.ja.md) allows a different ambient manifold near each singular point and requires no global labels for branches. With unbounded dimension or branch count, the proof partitions the space into open and closed pieces by dimension. It assembles the [finite sequences](LOCAL_BRANCH_RESOLUTION.ja.md) on those pieces into a locally finite sequence on the whole space.

In the [supplement](CHAPTER_III_SUPPLEMENT.md), `III.2.(164)` through `III.2.(168)` are formulas for the gradient estimate, local frames, exceptional multiplicity, pushforward and the resolved ideal. Without parentheses, `III.2.164` through `III.2.168` refer to vanishing ideals, Oka–Cartan, the topology of sections, Oka’s third coherence theorem and normalization of a cusp. The numbered index covers all five items.

## Complex spaces, divisors and coherent sheaves

Start with the [ANNS formulation of Oka’s second coherence theorem](../ANNS/ChapterIII/ComplexSecondCoherence.lean), III.2.163. The following example also covers the local Nullstellensatz, reduction, branches and dimension.

```sh
lake exe cache get
lake build ANNS.ChapterIII.LocalGeometry
lake env lean Examples/LocalGeometry.lean
```

To try another example, replace `LocalGeometry` in both commands with its name in the table.

| ANNS | Topic | Example |
| --- | --- | --- |
| III.2.27–32 | Analytic subsets, closed subspaces and the double point | [ComplexSpaces](../Examples/ComplexSpaces.lean) |
| III.2.33–36 | Lifting maps and coherence of the structure sheaf | [HolomorphicMaps](../Examples/HolomorphicMaps.lean) |
| III.2.37–41, 163–164 | Rückert’s Nullstellensatz, reduction, local branches and Oka’s second coherence theorem | [LocalGeometry](../Examples/LocalGeometry.lean) |
| III.2.42–43 | Branched coverings and local parametrization | [FiniteProjections](../Examples/FiniteProjections.lean) |
| III.2.44–46, 48 | The regular locus, global components and upper semicontinuity of local dimension | [GlobalGeometry](../Examples/GlobalGeometry.lean) |
| III.2.47, 49–51 | A nodal cubic, mixed dimensions and codimension | [CurvesAndCodimension](../Examples/CurvesAndCodimension.lean) |
| III.2.52–54, 169 | The singular locus, finite maps and Grauert’s direct image theorem | [SingularAndFinite](../Examples/SingularAndFinite.lean) |
| III.2.55–57 | Triangulations adapted to analytic sets and a gradient estimate independent of principalization | [Triangulations](../Examples/RealAnalyticTools.lean) · [Gradient inequality](../Examples/GradientWithoutResolution.lean) |
| III.2.58 | Bundles and locally free sheaves on reduced complex spaces | [BundlesOnSpaces](../Examples/BundlesOnSpaces.lean) |
| III.2.59–60 | Weil divisors and local equations of hypersurfaces | [DivisorsAndEquations](../Examples/DivisorsAndEquations.lean) |
| III.2.61–62 | Orders of vanishing at a point and along a hypersurface | [OrdersOfVanishing](../Examples/OrdersOfVanishing.lean) |
| III.2.63 | Local square integrability with logarithmic weights | [WeightedIntegrability](../Examples/WeightedIntegrability.lean) |
| III.2.64, 67 | Meromorphic functions, principal divisors and Cartier divisors | [PrincipalDivisors](../Examples/PrincipalDivisors.lean) |
| III.2.64 | Monomials and a plane cusp | [PlaneDivisors](../Examples/PlaneDivisors.lean) |

### Oka and Grauert in ANNS notation

- [III.2.163](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=525) gives coherence of the full vanishing ideal sheaf of an analytic subset, even on a nonreduced complex space. The accompanying theorem `common_generators` gives a single finite family of sections whose germs generate the ideal at every point of one neighborhood. III.2.164 compares the ideal on a closed subspace with the ambient ideal via a short exact sequence.
- [III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean) uses the direct image functor of II.3.99. For a proper holomorphic map between ANNS complex spaces and a coherent module, `theorem_2_169` gives coherence of all higher direct images, including degree zero. Use `coherent_direct` for the ordinary direct image. Both spaces may be nonreduced. III.2.54 uses the degree-zero case to compare local dimensions for finite maps.
- Both theorems use the [ANNS definition of a complex space](../Examples/ComplexSpaces.lean), which includes the Hausdorff and second-countability conditions. For the formulation of Grauert’s theorem by local equations without second countability, see the [Oka guide](OKA.md).

### Cartan A and B, and finiteness

- [III.2.157 and 165](../Examples/OkaCartanSpaces.lean) use holomorphic convexity and point separation. The comparison with Oka’s Stein condition on the reduction allows nilpotents. See the [equivalence with strong 1-completeness](../Examples/SteinVanishing.lean). On a Stein space, global sections generate the stalks of a coherent module over the original structure sheaf, and its cohomology vanishes in positive degrees. One finite family works on a neighborhood of a given compact set.
- [III.2.162](../Examples/OkaCartanDomains.lean) uses the holomorphic hull condition of §2.10. The [Levi problem examples](../Examples/LeviEquivalences.lean) also start from domains of holomorphy, plurisubharmonic exhaustions or the Levi criterion for C² boundaries.
- [III.2.174](../Examples/CartanSerreFiniteness.lean) gives finite-dimensional Hausdorff cohomology in every degree for coherent sheaves on compact complex spaces, including nonreduced spaces. In `scripts/lookup.py`, use `III.2.(174)` for the [Lelong number formula](../Examples/LelongNumbers.lean).

### Which hypotheses do the examples use?

- [III.2.55–56](ASSUMPTIONS.md#real-analytic-triangulation) use `theorem_2_55_global`, `analytic_pair_global` and `compact_homology_global` for a pure-dimensional ambient complex manifold. For code calling `theorem_2_55`, `analytic_pair` or `compact_homology`, pass `real_triangulation` as the first argument. The [homology conclusion](#triangulations) also holds in arbitrary complex spaces.
- [III.2.57 and formula (164)](../Examples/GradientWithoutResolution.lean) prove the gradient inequality via analytic curves, including at critical points. In the [alternative proof](../Examples/GradientFromResolution.lean), [this example](../Examples/LocalHypersurfaces.lean) supplies `PrincipalResolution n` in every dimension using `GradientBridge.principal_resolution Marked.principalization_input n`.
- [III.2.67](../Examples/PrincipalDivisors.lean) identifies Cartier and Weil divisors on a complex **manifold**. The construction of local fractions also works on singular and nonreduced spaces. The comparison of divisor groups here is limited to manifolds.

## §§2.1–2.3 · Complex manifolds, holomorphic vector bundles and Chern curvature

The examples below use separate imports. For instance, to compare curvature with the first Chern class in III.2.22, run the following from the project root.

```sh
lake exe cache get
lake build ANNS.ChapterIII.ChernComparison
lake env lean Examples/ChernComparison.lean
```

To try another row, replace `ChernComparison` in both commands with the example name. The [source of each example](../Examples) gives the precise import and hypotheses.

| ANNS | Topic | Example |
| --- | --- | --- |
| III.2.1–5 | Atlases, locally ringed spaces and coherence | [ComplexManifolds](../Examples/ComplexManifolds.lean) |
| III.2.6 | Hermitian metrics, fundamental forms and normal coordinates | [HermitianManifolds](../Examples/HermitianManifolds.lean) |
| III.2.7–8 | Vanishing ideals and the structure sheaf of a submanifold | [Submanifolds](../Examples/Submanifolds.lean) |
| III.2.9–10 | Holomorphic immersions, proper embeddings and Levi leaves | [Immersions](../Examples/Immersions.lean) |
| III.2.11–12 | Holomorphic bundles and locally free sheaves | [HolomorphicBundles](../Examples/HolomorphicBundles.lean) |
| III.2.13–14, 16 | Rank jumps and the kernel, image and cokernel sheaves | [BundleMorphisms](../Examples/BundleMorphisms.lean) |
| III.2.14–15 | Bundle operations, the Picard group and the blow-up of the origin | [BundleOperations](../Examples/BundleOperations.lean) |
| III.2.15 | Blowing up a point on a complex manifold | [PointBlowups](../Examples/PointBlowups.lean) |
| III.2.17 | The Dolbeault operator on bundle-valued forms | [ValuedForms](../Examples/ValuedForms.lean) |
| III.2.18 | Maximal ideals, twists and currents | [SheafNotation](../Examples/SheafNotation.lean) |
| III.2.19 | Extending a connection from sections to forms | [BundleConnections](../Examples/BundleConnections.lean) |
| III.2.20 | Existence and uniqueness of the Chern connection | [ChernConnections](../Examples/ChernConnections.lean) |
| III.2.21 | Local weights and independence of the curvature class | [LineCurvatureForms](../Examples/LineCurvatureForms.lean) |
| III.2.22 | The first Chern class and real de Rham cohomology | [ChernComparison](../Examples/ChernComparison.lean) |
| III.2.23–24 | Tangent metrics on the projective line, the plane and the disk | [SurfaceMetrics](../Examples/SurfaceMetrics.lean) |
| III.2.25–26 | Integral degrees and the Fubini–Study metric | [ProjectiveDegrees](../Examples/ProjectiveDegrees.lean) |

### From local frames to sheaves

III.2.12 sends a holomorphic bundle to its sheaf of holomorphic sections. This gives a bijection on isomorphism classes with locally free sheaves of the same rank, including rank zero. In III.2.13, multiplication by the coordinate on the complex line illustrates a distinction between the kernel on a fiber and the fiber of the kernel sheaf. At the origin the fiber map is zero, while the kernel sheaf is zero everywhere.

[III.2.15](../Examples/PointBlowups.lean) constructs the blow-up at a point of positive local dimension. The exceptional fiber is the projectivized tangent space. The projection is an isomorphism away from the center and, in local dimension one, over the center as well.

### From curvature to an integer

III.2.20 characterizes the Chern connection of a smooth Hermitian metric by metric compatibility and the prescribed (0,1) part. For a holomorphic line bundle on a Hausdorff, paracompact complex manifold, [III.2.22](../Examples/ChernComparison.lean) identifies the class of $(i/2\pi)\Theta_h$ with the image in real cohomology of the integral first Chern class from II.3.86.

On the projective line, [III.2.25](../ANNS/ChapterIII/ProjectiveSigns.lean) computes degrees by winding numbers. [Integration](../ANNS/ChapterIII/IntegralPeriod.lean) gives the same result with the complex orientation. In [III.2.26](../ANNS/ChapterIII/FubiniStudyMetric.lean), a hyperplane $H$ determines the quotient line $V/H$. Its quotient metric has positive curvature. The formula in the appendix is indexed as `III.2.(395)`.

```sh
python3 scripts/lookup.py III.2.22 --lean --match proposition_2_22
python3 scripts/lookup.py III.2.25 --lean --match degree_tangent
python3 scripts/lookup.py 'III.2.(395)' --lean --match formula_395
```

## §1 · Complex analysis on domains in ℂⁿ

| ANNS | What to try | Example |
| --- | --- | --- |
| III.1.1–10, 25 | Bidegrees, positivity, normal coordinates and volume | [Positive forms](../Examples/PositiveForms.lean) |
| III.1.5–6 | The measure formulation and the cases p = 1 and p = n | [Positive currents](../Examples/EndpointCurrents.lean) |
| III.1.11–17 | The complex Hessian, a defining function and its Levi form | [Levi forms](../Examples/LeviForms.lean) |
| III.1.18–23 | Hartogs’ theorem, weak solutions and power series | [Separate holomorphy](../Examples/SeparateAnalyticity.lean) |
| (120)–(124), pp. 363–373 | Cauchy estimates, Montel’s theorem, local flows and inverse maps | [Several variables](../Examples/SeveralVariables.lean) |
| (125)–(128) | Pullbacks and coordinate invariance | [Coordinates](../Examples/CoordinateInvariance.lean) |
| III.1.24, 27, 28 | Boundary norms, completion, estimates on a cylinder | [Selected variables](../Examples/SelectedVariables.lean) |
| III.1.26, 28–34 | Weierstrass division and preparation, Noetherianity and factorization | [Local algebra](../Examples/LocalAlgebra.lean) |
| III.1.35–41 | Relations, common generators near a point, Oka’s first coherence theorem | [First coherence](../Examples/FirstCoherence.lean) |
| III.1.38–45 | Vanishing ideals, matrices, bounded-degree relations and stabilization | [Coherent sheaves](../Examples/CoherentSheaves.lean) |

Run `lake exe cache get` in the project root once. Choose a pair of commands to try one part of the library.

| Topic | Build | Check the example |
| --- | --- | --- |
| III.1.1–10, 25 | `lake build ANNS.ChapterIII.PositiveForms` | `lake env lean Examples/PositiveForms.lean` |
| III.1.5–6 | `lake build ANNS.ChapterIII.EndpointCurrents` | `lake env lean Examples/EndpointCurrents.lean` |
| III.1.11–17 | `lake build ANNS.ChapterIII.LeviForms` | `lake env lean Examples/LeviForms.lean` |
| III.1.18–23 | `lake build ANNS.ChapterIII.SeparateAnalyticity` | `lake env lean Examples/SeparateAnalyticity.lean` |
| (120)–(124) | `lake build ANNS.ChapterIII.SeveralVariables` | `lake env lean Examples/SeveralVariables.lean` |
| (125)–(128) | `lake build ANNS.ChapterIII.CoordinateInvariance` | `lake env lean Examples/CoordinateInvariance.lean` |
| III.1.41 | `lake build ANNS.ChapterIII.OkaFirst` | `lake env lean Examples/FirstCoherence.lean` |
| III.1.28–34 | `lake build ANNS.ChapterIII.LocalAlgebra` | `lake env lean Examples/LocalAlgebra.lean` |
| III.1.24, 27 | `lake build ANNS.ChapterIII.SelectedVariables` | `lake env lean Examples/SelectedVariables.lean` |

## Start with the theorem you need

The commands below print Lean imports and checks. They run before the library is built. Use `--all` for all declarations at a number or `--match` for one aspect.

```sh
python3 scripts/lookup.py III.1.18 --lean --limit 2
python3 scripts/lookup.py III.1.19 --lean --match weak_iff_analytic_representative
python3 scripts/lookup.py 'III.1.(120)' --lean --limit 1
python3 scripts/lookup.py III.1.P365 --lean --match compactAlgebra_complete
python3 scripts/lookup.py III.1.28 --lean --match theorem_1_28
python3 scripts/lookup.py III.1.28 --lean --match division_on_cylinder
python3 scripts/lookup.py III.1.41 --lean --all
```

After building, use a single import for the entry of interest. For example, the following checks division and preparation together.

```lean
import ANNS.ChapterIII.LocalAlgebra

#check ANNS.ChapterIII.Weierstrass.theorem_1_28
#check ANNS.ChapterIII.Weierstrass.theorem_1_29
#check ANNS.ChapterIII.theorem_1_33
```

### What does a weak solution give?

For an open set in ℂⁿ, [III.1.18](../ANNS/ChapterIII/HartogsWeak.lean) gives the series expansion, smoothness and the classical equations from separate holomorphy. [The weak condition](../ANNS/ChapterIII/WeakDbarTest.lean) includes local square integrability. III.1.19 gives a holomorphic function equal to the weak solution almost everywhere. Two such holomorphic representatives agree everywhere on the open set. The continuous case of III.1.18 applies to the original function.

```lean
import ANNS.ChapterIII.HartogsWeak

#check ANNS.ChapterIII.theorem_1_18
#check ANNS.ChapterIII.remark_1_19
#check ANNS.ChapterIII.theorem_1_18_continuous
#check ANNS.ChapterIII.Hartogs.Separate.analytic
```

III.1.20 and III.1.22 share the last declaration. The proof derives local boundedness and uses one-variable subharmonic estimates. For III.1.41, the [relations for separate holomorphy and weak data](../ANNS/ChapterIII/HartogsRelations.lean) use this comparison before applying the coherence theorem.

### Which positivity and which coordinates?

III.1.5 records a definition and compares smooth coefficients with their associated currents. III.1.6 compares weak and strong semipositivity at p = 1 and p = n. The measure used for current densities may be singular with respect to volume. These endpoint results leave the intermediate bidegrees open here.

In III.1.12–13 a reversal of the sign of a defining function swaps the positive and negative indices. In III.1.14 the order of the remainder depends on the C² or C³ hypothesis. III.1.25 gives holomorphic normal coordinates and the relation between the Riemannian volume and the top wedge power.

### Which division result?

- For a germ regular of order N in the last variable, [III.1.28](../ANNS/ChapterIII/WeierstrassDivision.lean) gives a quotient and a unique remainder with N coefficients. It allows N = 0. The proof applies preparation and the Oka division theorem for a distinguished polynomial.
- On a **fixed cylinder**, [division_on_cylinder](../ANNS/ChapterIII/HardyCylinder.lean) takes a normalized divisor and an explicit bound on its perturbation, with a contraction constant below one. It gives a norm bound on the quotient in the completion. The proof uses I.3.8 and the estimates (118)–(119). These hypotheses belong to this estimate.
- For III.1.29, the form of the preparation theorem in Oka gives the polynomial factor. Its degree and uniqueness are identified in ANNS. This changes the order of the proof in the notes. The [dependency test](../Verification/LocalAlgebraAudit.lean) guards against circularity.

### How does Oka’s theorem enter?

III.1.36 formulates local generation by one finite tuple spanning the stalks throughout a neighborhood. The Oka formulation uses finite type and kernels of maps from finite free sheaves. [The comparison](../ANNS/ChapterIII/CoherentDefinition.lean) proves both directions. The stalk calculations use II.3.58.

The [proof of III.1.41](../ANNS/ChapterIII/OkaFirst.lean) applies [Oka.AnalyticSheaf.oka_first](../Oka/FirstCoherence.lean) via that comparison on any open subset of ℂⁿ. The [proof-dependency test](../Verification/FirstCoherenceAudit.lean) requires the Oka theorem in III.1.41 and excludes it from the definition comparison. The case n = 0 is included. For III.1.37 the formalization covers the mathematical statements around (135), including local lifts and finite generation of the stalks.

For III.1.44–45 the [stabilization proof](../ANNS/ChapterIII/StrongNoetherian.lean) uses Oka’s result for directed families. The index and the neighborhood work for the whole compact set. For an arbitrary family of global sections, a finite subfamily suffices on each relatively compact open set.

## Sources and checks

[Oka 0.1135.0](OKA.md) has a separate Lean namespace. The [Chapter III source record](CHAPTER_III_SOURCES.json) lists imports and hashes. In III.2.8, the calculation of the vanishing ideal uses results on [coordinate subspaces](../Oka/CoordinateKernel.lean) and [local linear combinations](../Oka/NullDivision.lean). See [Ueda sources](UEDA_SOURCES.md), [attribution](THIRD_PARTY_NOTICES.md), [assumptions](ASSUMPTIONS.md) and [verification](VERIFICATION.md).
