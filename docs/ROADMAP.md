# Scope and next steps

The [numbered catalog](THEOREM_INDEX.md) tracks Chapters I–III and selected entries of Chapters IV and V. For results with imports and examples, see the [finder](search.html) and the [coverage table](../README.md#coverage). The catalog also records work outside the finder’s selection.

## Chapters I and II

- [Chapter I](CHAPTER_I_LOOKUP.en.md) covers all 236 numbered items and seven end exercises.
- [Chapter II](CHAPTER_II_LOOKUP.en.md) covers §§1–3 and the three end exercises. Search for `Siegel` or `優収束` to find [the majorant theorem, II.1.1](../Examples/Siegel.lean).

## Chapter III

The [Chapter III index](CHAPTER_III_LOOKUP.en.md) links to declarations for all 45 items of §1, 207 of 209 items in §2, 29 of 30 items in §3 and all three exercises. The two questions in §2 link only to the notes. For Exercise III.3 see the [adjunction formula](../Examples/SurfaceAdjunction.lean).

### Results and remaining work

- **III.2.55–56.** A [compatible triangulation](CHAPTER_III.md#triangulations) exists for a pure-dimensional complex manifold R, an analytic subset A and finitely many analytic subsets of A. For analytic C in A, arbitrarily small open neighborhoods of C in A strongly deformation retract onto C and allow flat extension. The [homology conclusion](../Examples/ExampleCompactHomology.lean) holds in all degrees for compact A even in an arbitrary ambient complex space. The [closed-space extension](../ANNS/ChapterIII/WeierstrassClosedGlobal.lean) of the triangulation uses a coherent defining ideal in R. Removing the ambient presentation for general singular complex spaces goes beyond III.2.55.
- **III.2.71 and (168).** [Principalization near a compact set](ASSUMPTIONS.md#local-principalization) holds for coherent ideals on complex manifolds in every dimension, provided the ideal is nonzero on every connected component. On [surfaces](SURFACE_RESOLUTION.ja.md), one can use point blowups. A [monomial presentation](MONOMIAL_PRINCIPALIZATION.ja.md) gives a global construction even for noncompact support.
- **III.2.72.** Every reduced complex space admits an [ordered, locally finite resolution](RESOLUTION.md). The same map has a finite factorization over any relatively compact open set, and globally when the singular locus is compact. Earlier results give [finite log resolutions near compact sets](../Examples/CompactPartResolution.lean) and [gluing with compatible final maps](../Examples/LocalResolutionSNC.lean). If each connected component of the singular locus is compact, a [single tower indexed by the natural numbers](../Examples/LocalResolutionSeries.lean) suffices. Requiring this ordering for all spaces has a counterexample.
- **Riemann surfaces.** The [index sum in III.2.178](CHAPTER_III.md#curve-index) uses the zero divisor of a holomorphic one-form and the canonical degree formula (219). Examples also compute the degrees of the canonical bundle on a complex torus and on the projective line.
- **Local dynamics.** [III §3](CHAPTER_III.md#local-dynamics) includes Denjoy’s theorem, [analytic circle conjugacy in III.3.5–6](CHAPTER_III.md#circle-conjugacy), [the local Brjuno and global Herman criteria in III.3.11](CHAPTER_III.md#herman-global), the [Brjuno–Yoccoz criterion](CHAPTER_III.md#brjuno-yoccoz), [Newton iteration](CHAPTER_III.md#newton-siegel), small cycles and [convergence of normalized exterior maps and their inverses](CHAPTER_III.md#exterior-convergence).
- **Siegel compacta.** [III.3.18](CHAPTER_III.md#siegel-compacta) constructs a Siegel compactum meeting the boundary of an admissible domain for any rotation angle. [III.3.24](CHAPTER_III.md#siegel-compacta) treats boundary contact for real quadratic irrational angles. In (265), [III.3.23(ii)](CHAPTER_III.md#exterior-convergence) gives convergence on an annulus across the circle and convergence of the rotation numbers.
- **Periodic points and dense orbits.** [III.3.27 and III.3.30](CHAPTER_III.md#siegel-compacta) concern each $K$ constructed in the proof of III.3.18 at an irrational angle. The approximation in `DiscLimit` gives the rotation comparison (266). Zero is the only periodic point in $K$. On $\partial K$, the points with dense two-sided orbit form a dense $G_\delta$ of full exterior harmonic measure. [Lean examples](../Examples/PerezBoundaryDynamics.lean) show how to obtain both conclusions on one compactum.
- **Chapter III.** See [local dynamics](CHAPTER_III.md#local-dynamics) for the hypotheses and scope of the results in §3. The two research questions link only to the lecture notes.

### Explicit assumptions

The [assumption registry](ASSUMPTIONS.md) records the proof of the former triangulation input for III.2.55 and explains the counterexample to the old ordering requirement for III.2.72. The comparison of intersection numbers with the integral cup product in [(202) and (203)](ASSUMPTIONS.md#smooth-oriented-triangulation) uses smooth oriented cells constructed by [`triangulable_of_pure`](../ANNS/ChapterIII/CupTriangulable.lean) on compact Hausdorff complex manifolds of pure dimension. [III.2.141](../Examples/CurveGeometricIntersection.lean) gives the degree map without a triangulation.

## Chapters IV and V

[IV.1.13](FORMAL_SPACES.md#pointed-germs) identifies morphisms of models centered at points with germs of holomorphic maps preserving the marked points. [IV.1.14](FORMAL_SPACES.md#center-adjunction) constructs the fully faithful left adjoint to the reduced center functor.

The [guide to formal complex spaces](FORMAL_SPACES.md#formal-spaces) connects intrinsic thickenings to coherent modules and [Theorems A and B](FORMAL_SPACES.md#formal-modules). [IV.2.17–19](FORMAL_SPACES.md#closed-formal) give closed formal subspaces, the formal space associated to a coherent ideal and exactness of completion on coherent modules. See [models](FORMAL_SPACES.md#models) and [jet functors](FORMAL_SPACES.md#jets) for the comparison maps.

[Finite jets and stalks](JET_LIMIT.md) covers IV.2.1, IV.2.4 and IV.2.20–21 for a fixed model, including the comparison derived from the two-variable holomorphic local ring. [Holomorphic germs and Ueda’s invertible sheaf](ADIC_GERMS.md) covers the coefficient calculation in IV.2.20, IV.2.22–24, the divergent formal unit in IV.6.4 and the comparison class in IV.6.5.

For strongly 1-convex manifolds, see the [formal principle for line bundles along the exceptional set](FORMAL_PRINCIPLE.md) (IV.6.15) and [comparison of completions](../Examples/AdicInvariance.lean) (IV.2.23). The coefficient calculations of IV.3.2–3 and IV.3.7 cover cohomological degrees zero and one in the unitary flat line bundle model.

For a smooth compact connected curve in a complex surface, [Ueda theory](UEDA.md) covers linearization at infinite type under normal bundle hypotheses (IV.8.13) and the existence and constancy results at positive finite type (V.4.6). Higher-dimensional centers and higher codimension are outside the current IV.8.13.

The [guide to pluriharmonic primitives](FORMAL_SPACES.md#primitives) connects V.4.7–8 to the existing proofs in Chapter III modules. The [examples](../Examples/UedaPrimitives.lean) extract the coboundary identity and the uniform error bound with a prescribed constant term.

[Extending conjugacy jets](JETS_AND_AFFINE.md#obstruction) treats the next coefficient in Schröder’s equation for a prescribed jet (IV.8.11). The [degree-two examples](../Examples/SchroederJets.lean) distinguish a unique correction, an obstruction and a free coefficient. The result for all nonresonant degrees concerns formal series.

[Koike–Ueda’s theorem](JETS_AND_AFFINE.md#affine) covers V.4.10(i)–(iii) for holomorphic affine line bundles. The [bundle coordinates](../Examples/Koike410Applications.lean) and the [norm of the divisor at infinity](../Examples/Koike410Scale.lean) give two ways to state the growth conditions. The [projective compactification](../ANNSUedaBridge/Koike410PCompactified.lean) supplies the data at infinity directly from the original bundle hypotheses.

For a unitary flat holomorphic line bundle over a compact connected Riemann surface, see [best constants and the formal principle](FLAT_BOUNDS.md) (IV.3.5–6, IV.3.8–9). Over an elliptic curve the library also describes [restriction from analytic germs to formal cohomology](JET_SERIES.md) (IV.3.4) and the [three cases in IV.6.14](ELLIPTIC_LINE.md). These results use a presentation on a finite good cover by planar charts. The general vector bundle case over a compact reduced complex space remains outside this selection.

The [suspension guide](SUSPENSION.md) explains the holonomies in (309), the normal bundle, how to compute the type from an iterate, and the connection with formal neighborhoods, jets and metrics. Check the scope of each statement before applying a result beyond the suspension example or to singular curves.

See the [verification record](VERIFICATION.md) and [input sources](external-inputs.json). Please report any discrepancy with the ANNS number and the full Lean declaration name.
