# Chapter III · Complex analysis and geometry

[日本語](CHAPTER_III.ja.md) · [Numbered lookup](CHAPTER_III_LOOKUP.en.md) · [All chapters](../README.md)

The [numbered index](CHAPTER_III_LOOKUP.en.md) covers **177 entries** in ANNS v1.2. It includes all 45 entries in [§1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=351) and 132 in [§2](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=414), namely III.2.1–121, 123–126, 157, 162–165, 169 and 174. The [supplement](CHAPTER_III_SUPPLEMENT.md) lists formulas (120)–(135), (138)–(186) and (395), plus five passages by page.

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
| III.2.96–99 | Integration on the regular locus, currents of Weil divisors and the Lelong–Poincaré formula | [Integration](../Examples/AnalyticIntegrationCurrents.lean) · [Divisors](../Examples/WeilDivisorCurrents.lean) · [Formula](../Examples/LelongPoincareCurrents.lean) |
| III.2.100–104 | Pullback by local potentials, Lelong numbers and decomposition of positive closed (1,1)-currents | [Pullback](../Examples/PullbackByPotentials.lean) · [Lelong numbers](../Examples/LelongNumbers.lean) · [Siu decomposition](../Examples/SiuPotentialComparison.lean) |
| III.2.105–113 | The Bochner–Kodaira–Nakano identity, L² solutions of the ∂̄ equation and estimates for singular metrics | [Identity](../Examples/BochnerKodairaNakano.lean) · [Complete Kähler case](../Examples/CompleteKahlerL2.lean) · [Estimate (187)](../Examples/SingularHormander.lean) |
| III.2.114–118 | Dolbeault resolutions for forms and currents, comparison with sheaf cohomology with and without compact supports, and local potentials | [Local exactness](../Examples/DolbeaultGrothendieck.lean) · [Comparison](../Examples/DolbeaultComparison.lean) · [Potentials](../Examples/OneOnePotentials.lean) |
| III.2.119–121 | Kodaira vanishing, harmonic representatives on a compact Hermitian manifold and Serre duality | [Kodaira](../Examples/Kodaira.lean) · [Hodge theory](../Examples/DolbeaultHodge.lean) · [Duality](../Examples/CompactSerreDuality.lean) |
| III.2.123–126 | Unitary flat structures, Kähler identities, the ∂∂̄ lemma and canonical Hodge decomposition | [Flat bundles](../Examples/UnitaryFlatBundles.lean) · [Identities](../Examples/UnitaryHodgeTheory.lean) · [∂∂̄ lemma](../Examples/CompactKahlerDoubleLemma.lean) · [Decomposition](../Examples/FlatHodgeDecomposition.lean) |

**III.2.122** on shrinking covers in Čech cohomology is outside the current coverage. In **III.2.126**, for a fixed unitary flat structure on a compact Kähler manifold of pure dimension, the decomposition is independent of the Kähler metric. With scalar coefficients, the results include evenness of odd Betti numbers and nonvanishing of the powers of the Kähler class through the top degree on a nonempty manifold.

### When are external results needed?

- **III.2.96, 98, 99 and 103** use [III.2.72](ASSUMPTIONS.md#desingularization-tower) for the general existence of integration currents. Given a divisor current, the Lelong–Poincaré identity itself needs no such input.
- **III.2.103** obtains local potentials from III.2.118. The general Siu decomposition also assumes [analyticity at positive rational thresholds](ASSUMPTIONS.md#siu-rational-levels). On curves, `Siu.theorem_2_103_curve` gives the decomposition and uniqueness without either external input.
- **III.2.113** assumes [global regularization with controlled curvature loss](ASSUMPTIONS.md#global-regularization) for a singular Hermitian line bundle metric. The estimate and weak equation follow in every positive degree. Use `theorem_2_113_smooth` when the metric equals a smooth one almost everywhere.

## Pluriharmonic and plurisubharmonic functions

When do holomorphic disks detect plurisubharmonicity? [III.2.88](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=468) gives the forward implication on every complex space. For upper semicontinuous functions the converse holds when the reduction is smooth. The general converse takes [a local hypothesis at singular points](ASSUMPTIONS.md#singular-disk-criterion).

The [combined example](../Examples/Potentials.lean) starts with the disk test on a compact connected space and deduces constancy. Compare the manifold case with the general case to see where the extra input enters. Once plurisubharmonicity is known, the maximum principle and constancy in III.2.90–91 require neither the singular disk hypothesis nor a resolution theorem.

```sh
lake build ANNS.ChapterIII.HolomorphicDiskCriterion ANNS.ChapterIII.ComplexMaximumPrinciple
lake env lean Examples/Potentials.lean
python3 scripts/lookup.py III.2.88 --lean --match disk_criterion_smooth_reduction
python3 scripts/lookup.py 'III.2.(169)' --lean --match formula_169
```

| ANNS | Result and scope | Examples |
| --- | --- | --- |
| III.2.73–74, (169) | Three point blowups resolve the cusp $y^2=x^3$ with exceptional coefficients 2, 3 and 6. The ideal $(x,y^2)$ requires two point blowups, its radical only one. | [Cusp](../Examples/CuspBlowups.lean) · [Fat point](../Examples/FatPointBlowups.lean) |
| III.2.75–79, (170) | A pluriharmonic function splits locally. On ℂ* the period determines the unique logarithmic coefficient in the global decomposition. | [Local theory](../Examples/PluriharmonicFunctions.lean) · [Obstruction](../Examples/PluriharmonicObstruction.lean) |
| III.2.80–84, (171) | Affine disks test plurisubharmonicity. In positive dimension a semipositive $i∂∂̄$ current characterizes the unique plurisubharmonic representative of a locally integrable real function. | [Line test](../Examples/PlurisubharmonicFunctions.lean) · [Currents](../Examples/PlurisubharmonicCurrents.lean) |
| III.2.85–86 | Strict plurisubharmonicity admits a perturbation test. A locally uniformly bounded above family has a plurisubharmonic upper envelope after regularization. | [Strictness](../Examples/StrictPlurisubharmonic.lean) · [Envelopes](../Examples/UpperEnvelopes.lean) |
| III.2.87–89 | Local extensions are independent of the embedding. A logarithm of a sum of squared moduli may take the value −∞. | [Spaces](../Examples/ComplexSpacePotentials.lean) · [Disks](../Examples/HolomorphicDiskCriterion.lean) · [Logarithms](../Examples/LogarithmicPoles.lean) |
| III.2.90–92 | The maximum principle applies on nonreduced spaces. At a plane triple point the two signs admit separate plurisubharmonic extensions, yet the function admits no C¹ extension. | [Maximum principle](../Examples/ComplexMaximumPrinciple.lean) · [Triple point](../Examples/TriplePointCounterexample.lean) |
| III.2.93–95 | On a manifold, local upper bounds characterize plurisubharmonic extension across a closed pluripolar set. Removing such a set preserves connectedness. | [Pluripolar sets](../Examples/PluripolarSets.lean) · [Removal](../Examples/PluripolarRemoval.lean) |

Use parentheses to distinguish [formula (169)](CHAPTER_III_SUPPLEMENT.md) on the cusp from [III.2.169](../ANNS/ChapterIII/ProperDirectImage.lean) on Grauert’s direct image theorem.

## Divisors and resolution of singularities

Version 0.59.0 added III.2.65–66 and 68–72. It also extended III.2.67 on stalks and exact sequences and III.2.57 on the gradient inequality. See the [combined example](../Examples/DivisorResolution.lean). To try the quadratic cone alone, run the first two commands.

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

### Where existence enters

- **III.2.71** assumes [local principalization](ASSUMPTIONS.md#local-principalization) for a coherent ideal on a complex manifold, nonzero on each connected component. Near a compact set the input supplies a finite sequence of blowups along smooth closed centres, invertibility of the extended ideal and simple normal crossings of its zero set. [Formula (168)](../Examples/LogResolutions.lean) gives the unique effective Cartier divisor for a given log resolution.
- **III.2.72** assumes a [desingularization tower](ASSUMPTIONS.md#desingularization-tower) over a reduced complex space. The [proper modification](../Examples/Desingularization.lean) is an isomorphism over the regular locus, and the sequence stabilizes over relatively compact opens. Compactness of the singular locus suffices for a finite sequence. Simple normal crossings of its inverse image require further principalization. For compact spaces the input of III.2.71 suffices for this step. When only the singular locus is compact, the input includes gluing to the identity.

In the [supplement](CHAPTER_III_SUPPLEMENT.md), `III.2.(164)` through `III.2.(168)` are formulas for the gradient estimate, local frames, exceptional multiplicity, pushforward and the resolved ideal. Without parentheses, `III.2.164` through `III.2.168` refer to vanishing ideals, Oka–Cartan, the topology of sections, Oka’s third coherence theorem and normalization of a cusp. The numbered index covers III.2.164 and III.2.165 in this group.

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
| III.2.55–57 | Triangulations and the gradient inequality under explicit hypotheses | [RealAnalyticTools](../Examples/RealAnalyticTools.lean) |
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

- [III.2.157 and 165](../Examples/OkaCartanSpaces.lean) use holomorphic convexity and point separation. The comparison with Oka’s Stein condition on the reduction allows nilpotents. The equivalence with strong 1-completeness lies outside this entry. On a Stein space, global sections generate the stalks of a coherent module over the original structure sheaf, and its cohomology vanishes in positive degrees. One finite family works on a neighborhood of a given compact set.
- [III.2.162](../Examples/OkaCartanDomains.lean) uses the holomorphic hull condition of §2.10 for domains. If your hypothesis is a different pseudoconvexity condition, the implication to this hull condition is a separate step.
- [III.2.174](../Examples/CartanSerreFiniteness.lean) gives finite-dimensional Hausdorff cohomology in every degree for coherent sheaves on compact complex spaces, including nonreduced spaces. In `scripts/lookup.py`, use `III.2.(174)` for the [Lelong number formula](../Examples/LelongNumbers.lean).

### Which hypotheses do the examples use?

- [III.2.55](ASSUMPTIONS.md#real-analytic-triangulation) assumes the existence of a compatible real analytic triangulation. In III.2.56, `remark_2_56` starts with a given triangulation. Applying this result to analytic subsets via `analytic_pair` or `compact_homology` uses the assumption of III.2.55.
- [III.2.57 and formula (164)](ASSUMPTIONS.md#local-principal-resolution) use local principalization for a single holomorphic germ. The proof of the gradient inequality also has versions for noncritical points and for real dimension at most one that require no such input. The [derivation](../Examples/GradientFromResolution.lean) supplies the single-germ hypothesis from the same local principalization input as III.2.71.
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

This release includes [all 4,276 modules of Oka 0.1135.0](OKA.md) in a separate Lean namespace with no dependency on ANNS. Chapter III imports 66 modules directly and uses 985 including dependencies. All 985 source files match Oka 0.64.0. The [source record](CHAPTER_III_SOURCES.json) lists direct imports, source hashes and the basis for each entry. In III.2.8, the computation of the vanishing ideal uses results on [coordinate subspaces](../Oka/CoordinateKernel.lean) and [local linear combinations](../Oka/NullDivision.lean). See [attribution](THIRD_PARTY_NOTICES.md), [assumptions](ASSUMPTIONS.md) and [verification](VERIFICATION.md).
