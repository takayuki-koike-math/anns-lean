# Chapter I §8 — duality, geometry and exercises in v0.44.1

**I.8.49 and I.8.53 now have proofs under either printed hypothesis.** The result includes noncompact manifolds and nontrivial flat complex coefficients. The main source is [NativePoincareTheorem.lean](../ANNS/ChapterI/NativePoincareTheorem.lean). Begin with the [exhaustion example](../Examples/ExhaustionDuality.lean) or the [open-domain example](../Examples/NoncompactPairing.lean).

Of 68 numbered items in §8, **53 are proved and 15 are partial**. All seven mini-exercises are proved. All seven Chapter I end exercises are proved. These counts concern the claims in the [catalog](THEOREM_INDEX.md). Chapter I still has open items.

## Using the results

Run these commands from the package root. The first two emit Lean code you can paste into a downstream file. The third gives the full scope, source locations and all related declarations. The last illustrates the distinct numbering of the chapter-end exercises.

```sh
python3 scripts/lookup.py I.8.49 --lean
python3 scripts/lookup.py I.8.53 --lean
python3 scripts/lookup.py I.8.11
python3 scripts/lookup.py "Exercise I.6" --lean
```

The [short lists](entrypoints.json) cover 26 items with 78 selected declarations. Other exact numbers with declarations return all their locations as imports and checks. Partial entries carry their remaining work as Lean comments. For citations record the ANNS v1.2 number, the declaration name and the software version or commit.

```lean
import ANNS.ChapterI.PoincareStrongGeneral
import ANNS.ChapterI.SupportedIntegrationGeneral

open ANNS.NativeFixedIntegration

#check PoincareHypotheses
#check poincareEquiv
#check poincareEquiv_integral
#check ordinaryGeometricIntegrationEquiv
#check compactSupportIntegrationEquiv
#check compactSupportIntegrationEquiv_integral
#check four_groups_finite
#check poincareStrongGeneral
#check supportedRegular_d
#check supportedIntegrationGeneral_classOf
```

## The two integration comparisons

Take a Hausdorff σ-compact oriented smooth real n-manifold without boundary. A flat cocycle, its flatness proof, an adapted bundle atlas, orientation data and a compact exhaustion appear as explicit parameters. The coefficient fibers are modeled on finite complex coordinate spaces. A global parallel frame is unnecessary. The ordinary degree **p** in Lean is the book's **q**. Lean uses a second degree **q** and a proof of **p + q = n**.

| Question | Declaration in `ANNS.NativeFixedIntegration` | Hypotheses and conclusion |
| --- | --- | --- |
| Does the integral see every class? | `openPoincarePairing_bijective` | On every open subset, ordinary cohomology identifies with the full algebraic dual of complementary compact-support cohomology for the dual coefficients. |
| Does annihilation give a primitive? | `ordinary_primitive_iff_integrals_zero`, `compact_primitive_iff_integrals_zero` | Both radicals vanish. The second criterion produces a compactly supported primitive. |
| What about the topology? | `ordinary_hausdorff`, `compactSupport_t2`, `poincareStrongGeneral` | Both quotients are Hausdorff. The original ordinary Fréchet quotient is continuously linearly equivalent to the strong dual of the LF compact-support quotient on any such manifold. |
| Is finite type needed for the first comparison? | `ordinaryGeometricIntegrationEquiv` | Ordinary forms give the signed current cohomology by integration even without a finiteness assumption. |
| What is the compact-support map? | `supportedRegularLM`, `supportedRegular_d`, `supportedIntegrationGeneral_classOf` | Every compactly supported form produces a continuous functional on all smooth test forms. The differential commutes with integration and the class of a closed form maps to the class of this functional, even on unrestricted ends. |
| Which dimensions are finite? | `ordinary_finite`, `poincare_finrank`, `four_groups_finite` | Under either printed hypothesis the ordinary form, ordinary current, complementary dual compact form and dual compact current groups have the same finite dimension. |

**Order and support.** The dual-first pairing (44) equals the ordinary-first integral times `(-1 : ℂ)^(p*q)`. [Integration against compact forms](../ANNS/ChapterI/SupportedRegularCurrent.lean) is continuous on the full test space. The [cochain identity](../ANNS/ChapterI/SupportedRegularDifferential.lean) uses the signed transpose differential. [Representative evaluation](../ANNS/ChapterI/CompactCurrentEvaluation.lean) covers degree zero and positive degrees. The [general comparison](../ANNS/ChapterI/SupportedIntegrationGeneral.lean) agrees with the previous evaluation-based comparison. It uses the actual signed integer grading for dual coefficients.

### Separating duality from finite dimension

[An example with unrestricted ends](../Examples/UnrestrictedDuality.lean) uses only the geometric data above. For the [strong topology](../ANNS/ChapterI/PoincareStrongGeneral.lean), the comparison with the full algebraic dual gives a surjection from ordinary cycles onto scalar families indexed by a basis of compact-support classes. First countability forces that basis to be countable. The Fréchet open mapping theorem then applies. A [continuous functional on the product](../ANNS/ChapterI/FullDualProduct.lean) uses only finitely many coordinates. It therefore comes from a single compact-support class. Banach–Steinhaus supplies [continuity for bounded convergence](../ANNS/ChapterI/StrongDualSeparate.lean). The original quotient is Hausdorff in all degrees, so I.8.50 applies to the [continuous transpose](../ANNS/ChapterI/SupportedDualTranspose.lean) even when dimensions are infinite. Finite dimensionality is a separate conclusion.

### Why finite dimensionality follows

1. [Reversed test duals](../ANNS/ChapterI/ReverseTestDual.lean) and the [open comparison](../ANNS/ChapterI/NativeGeneralDuality.lean) use algebraic extension of functionals and exact Čech rows. This step does not assume closed ranges or finite cohomology. [Vanishing criteria](../ANNS/ChapterI/NativePairingNondegenerate.lean) and [Hausdorffness](../ANNS/ChapterI/NativePairingHausdorff.lean) follow from actual integration.
2. If open sets U and W satisfy U ⊆ L ⊆ W with L compact, restriction from W to U has [finite rank](../ANNS/ChapterI/NativeFiniteRestriction.lean). Mayer–Vietoris and shrinking the overlap reduce the degree. This immediately treats compact bases.
3. In the noncompact case take the printed smooth exhaustion, with compact closed sublevels and a bound above all critical values. Local normal coordinates give a ball and a lower half-ball. [Relative germs](../ANNS/ChapterI/NativeRelativeGerms.lean) allow primitives to be patched on smaller neighborhoods of compact sublevels.
4. A class vanishing below a sufficiently high regular level keeps vanishing as the level increases. Compact tests detect vanishing at limiting heights. See [support detection](../ANNS/ChapterI/NativeSupportDetection.lean) and [the exhaustion argument](../ANNS/ChapterI/NativeExhaustionCore.lean). Restriction to a precompact open sublevel is therefore injective, so the preceding finite-rank result applies. The printed unboundedness condition is retained in `PoincareHypotheses`.

This proof needs no triangulation, topological good cover, product structure at infinity or doubling theorem. The earlier cover-based variants remain available. The authorized triangulation statement has no active global instance. See [the input register](external-inputs.json).

## Other completed items

| ANNS | Main result and checkable use |
| --- | --- |
| I.8.1, 3, 6 | [Regular fibers](../ANNS/ChapterI/RegularFiberEmbedding.lean) are closed embedded smooth manifolds. The geodesic spray on the tangent bundle is obtained from the metric. Integral curves satisfy the coordinate equations. The exponential is smooth near the zero section and its derivative there is addition in local coordinates. [Normal coordinates](../Examples/NormalCoordinates.lean) |
| I.8.4, 5, 7 | [Orthogonal splittings](../Examples/BundleExactSplitting.lean), the [normal quotient and tube](../Examples/NormalQuotientTube.lean) for an arbitrary smooth embedding, and a [local trivialization](../Examples/ProperSubmersion.lean) for proper surjective submersions. The tube does not require a closed or compact submanifold. |
| I.8.9 | The poles are the only stationary points. The middle sublevels have smooth interval coordinates. The [attaching map](../ANNS/ChapterI/CircleHeightCell.lean) identifies the two endpoints with the minimum. |
| I.8.12–13 | [Relative smoothing](../Examples/RelativeWhitney.lean) into arbitrary manifold targets and smoothing of homotopies preserving endpoints. |
| I.8.42, 46 | [Parallel transport and pullback](../Examples/FlatHomotopy.lean) for nontrivial coefficients, ordinary cylinder projection and [compactly supported integration along the interval](../Examples/FlatCompactCylinder.lean). Compact supports are represented by smooth extension by zero to the real cylinder with compact support inside the open cylinder. |
| I.8.56, 58 | [Separation](../Examples/Separation.lean) via a cooriented hypersurface and degree-zero cohomology. The plane case uses local ambient hyperplane charts. No assertion about arbitrary continuous Jordan parametrizations is added. |
| I.8.67–68 | [Foliations](../Examples/Foliation.lean), local plaque changes and holonomy. Submersion holonomy germs are trivial. Flat horizontal germs agree with monodromy and a fixed point gives an embedded graph leaf. |
| I.9.1, Exercise I.6 | Laurent splitting, actual charts and function spaces on the sphere, and [three difference maps](../Examples/SphereDifference.lean). All three cokernels vanish. The holomorphic and locally constant kernels are diagonal, while the smooth kernel identifies with global smooth sections and is infinite dimensional. These are linear statements. Appendix pp. 869–870. |
| Exercise I.1(ii) | [Rouché and root matching](../Examples/RoucheRoots.lean) prove continuity with multiplicities using the matching metric. This is independent of the properness proof in part (i). Appendix p. 862. |

## Mini-Exercise I.8.11, Appendix pp. 848–849

The [height calculation](../Examples/MorseLevels.lean) checks the critical points, Hessians and indices on the embedded torus. A [descending motion](../ANNS/ChapterI/TorusInterior.lean) makes the inclusion of each regular strict sublevel into its closed sublevel a homotopy equivalence. [The four stages](../ANNS/ChapterI/TorusHandleDecomposition.lean) use representative heights −2, 0 and 2 and the full surface. The first rectangle attaches to a disk and the second to opposite boundary circles of an annulus. The latter construction works at every height between 1 and 3. The upper disk caps the entire remaining boundary. The gluing maps are quotient maps. The [attaching coordinates](../ANNS/ChapterI/TorusAttachingMaps.lean) and [smooth ambient parametrizations and inverses](../ANNS/ChapterI/TorusSmoothSaddle.lean) include the edges. Changes of the underlying disk and annulus models are by homeomorphisms. No general smoothing or Morse theorem is required for this description. The [square presentation](../ANNS/ChapterI/TorusCells.lean) and [cell partition](../ANNS/ChapterI/TorusCellPartition.lean) give one vertex, two edges and one face. See the [downstream example](../Examples/TorusHandles.lean).

## What remains in the fifteen partial entries

| ANNS | Proven scope and remaining dependency |
| --- | --- |
| I.8.22 | The boundary-adapted ambient region theorem needs a bridge to abstract manifolds and embedded submanifolds with boundary. [Connections and their duals](../Examples/ConstructedConnections.lean) are constructed by a subordinate partition. An arbitrary prescribed connection [extends to the joined atlas](../ANNS/ChapterI/ConnectionExtension.lean). Its values are unique on each target and [both covariant derivatives agree](../ANNS/ChapterI/ConnectionIndependence.lean) on sections smooth in the two atlases. Additional coefficient operations remain. |
| I.8.29–36, 40 | General variable principal symbols, localization of Sobolev estimates and compactness, regularity, domains, measure and the geometric estimates remain. Circle cases and specific Euclidean systems are indexed individually. |
| I.8.60–61, 63 | [Euclidean forms](../Examples/CompleteEuclideanForms.lean) satisfy all five I.8.63 conclusions in every degree. For general complete manifolds and unitary coefficients the cutoff criterion still needs geometric realizations, local regularity and estimates. The Hodge star, domain and geometric adjoint bridges remain. The cited [De4] VIII (2.4), (3.2) is not assumed. |
| I.8.65 | The one-dimensional system principle and analytic case are proved. The higher-dimensional smooth reduction explicitly takes `BallPrinciple` as a hypothesis. Proving it and realizing the Hodge system remain. Source pointers are [Ar] pp. 235–236 and Remark 3 on p. 248, and [Sa] §2 p. 212. |
| I.8.66 | [Harmonic embedding](../Examples/HarmonicGeometry.lean) uses 2n+1 real coordinates for Euclidean spaces of dimension n ≥ 2 with finitely many punctures. Logarithmic or Newtonian poles ensure properness. The general Riemannian case cited to [GW] p. 231 remains. |

These source pointers record the ANNS dependencies. No theorem from those references has been accepted as an extra axiom. See the [verification record](VERIFICATION.md) and the [previous general de Rham comparison](I8_GENERAL_DE_RHAM_PROGRESS.md).
