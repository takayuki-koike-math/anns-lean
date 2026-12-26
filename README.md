# ANNS Lean

[日本語](README.ja.md) · **[Search online](https://tkoike.com/lecture/komaba2026/?lang=en#lean)** · [Examples](#examples) · [Coverage](#coverage) · [Build and reuse](#build-and-reuse) · [Verification](docs/VERIFICATION.md)

## About this project

ANNS Lean is a Lean 4 library of established results in complex analytic geometry, Ueda theory and local dynamics in one complex variable. Look up a theorem by name or by number in Takayuki Koike’s [*Complex Analytic Geometry and Dynamics on Analytic Neighborhood Spaces*](https://tkoike.com/lecture/komaba2026/?lang=en#notes) (ANNS, v1.2). Check the hypotheses, read the proof and import it into your own project.

The library covers [Cartan’s theorems A and B on Stein spaces](ANNS/ChapterIII/SteinSpaceNumbers.lean#L45), [Grauert’s direct image theorem](ANNS/ChapterIII/ProperDirectImage.lean#L43), [linearization of holomorphic germs](docs/CHAPTER_III.md#brjuno-yoccoz) and [Ueda’s theorems for curves in complex surfaces](docs/UEDA.md). **The main results included from Chapter III §2 require no [external theorem inputs](docs/ASSUMPTIONS.md).**

## Examples

**Vanishing on Stein spaces ([Cartan’s theorem B, III.2.165](https://tkoike.com/lecture/komaba2026/?lang=en&anns=III.2.165#lean))**

For a coherent analytic sheaf $\mathcal{F}$ on a Stein space $X$, we have $H^q(X,\mathcal{F})=0$ for every $q \ge 1$. The space may have singularities.

```lean
import ANNS.ChapterIII.OkaCartanSpaces

#check ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.theorem_2_165_B
```

In the [worked example](Examples/OkaCartanSpaces.lean), `c` verifies that $R$ is a complex space, `p` the Stein condition, `h` coherence and `e` the inequality $1 \le q$. With these hypotheses, the proof is one line.

```lean
example (q : ℕ) (e : 1 ≤ q) :
    IsZero ((sheafCohomology (TopCat.of R.space) (structureSheaf R) ⊤ q).obj M) :=
  theorem_2_165_B c p h q e
```

[Try it in Lean](#build-and-reuse) · [Theorem statement](ANNS/ChapterIII/SteinSpaceNumbers.lean#L56) · [Examples for A and B](Examples/OkaCartanSpaces.lean)

| What you can prove | Lean code |
| --- | --- |
| The direct image and all higher direct images of a coherent sheaf under a proper holomorphic map are coherent. | [Grauert’s direct image theorem, III.2.169](ANNS/ChapterIII/ProperDirectImage.lean#L43) |
| A smooth compact connected curve of positive finite type in a complex surface admits a strictly plurisubharmonic function on a punctured neighborhood. | [Ueda’s theorem, V.4.6](Examples/UedaFiniteType.lean) |
| Characterize linearizability of $z \mapsto e^{2\pi i\theta}z + z^2$ at zero for irrational $\theta$. | [Brjuno–Yoccoz criterion, III.3.12](docs/CHAPTER_III.md#brjuno-yoccoz) |
| On a formal complex space with Stein zeroth stage, prove global generation and higher cohomology vanishing for coherent modules. | [Cartan’s theorems A and B, IV.2.16](docs/FORMAL_SPACES.md#formal-modules) |
| Construct a positive metric on the canonical bundle of a connected compact Riemann surface covered by the disk and compute its degree $2g-2>0$. | [Calculation for III.2.177](docs/CHAPTER_III.md#curve-metrics) |
| Find the sum of the indices of the real vector field associated to a nonzero holomorphic one-form on a compact connected Riemann surface of genus $g$. The sum is $2-2g$. | [Index formula, III.2.178](docs/CHAPTER_III.md#curve-index) |
| Conjugate an orientation-preserving real analytic circle diffeomorphism to a rotation. | [Quadratic irrational or Diophantine rotation number, III.3.5–6](docs/CHAPTER_III.md#circle-conjugacy) |
| Find the rotation numbers that guarantee analytic conjugacy for all maps close to the rotation or for all real analytic circle diffeomorphisms preserving orientation. | [Brjuno and Herman criteria, III.3.11](docs/CHAPTER_III.md#herman-global) · [Lean examples](Examples/HermanCriteria.lean) |
| For a germ fixing zero with multiplier of modulus one, find an invariant compact connected set that contains zero and meets the boundary of a prescribed admissible domain. | [Pérez-Marco’s theorem, III.3.18](docs/CHAPTER_III.md#siegel-compacta) · [Lean examples](Examples/PerezContact.lean) |
| For an irrational rotation angle, identify the periodic points of each $K$ constructed in III.3.18 and compute the harmonic measure of points with dense two-sided boundary orbit. | [III.3.27 and III.3.30](docs/CHAPTER_III.md#siegel-compacta) · [Lean examples](Examples/PerezBoundaryDynamics.lean) |
| Bound the Laurent coefficients of a univalent exterior map and the diameter of the compact set it omits. | [Area theorem and III.3.22](ANNS/ChapterIII/PerezAreaTheorem.lean) |
| Embed the local ring of a complex space at a point of the center into the stalk of the completed structure sheaf. | [Stalk map in IV.2.18](docs/FORMAL_SPACES.md#completion) · [Lean examples](Examples/FormalSpaces.lean) |
| Write a holomorphic Čech 1-cocycle with values in a unitary flat line bundle on a compact Kähler manifold as the coboundary of a pluriharmonic 0-cochain. | [V.4.7 and the finite normal jet in V.4.8](docs/FORMAL_SPACES.md#primitives) · [Lean examples](Examples/UedaPrimitives.lean) |

<details>
<summary>More Lean examples by topic</summary>

| Topic | Lean examples |
| --- | --- |
| One-variable complex analysis | [Liouville’s theorem](Examples/OneSidedLiouville.lean) · [Lelong–Poincaré formula](Examples/LelongPoincare.lean) |
| Formal power series | [Siegel’s majorant theorem](Examples/Siegel.lean) |
| Sheaf cohomology | [Resolutions with flat coefficients](Examples/FlatSheafResolutions.lean) · [Compact supports](Examples/CompactIntegrationFormula.lean) |
| Several complex variables | [Hartogs’ theorem](Examples/SeparateAnalyticity.lean) · [Oka’s first coherence theorem](Examples/FirstCoherence.lean) |
| Riemann surfaces | [Uniformization and universal covers](Examples/Uniformization.lean) · [Riemann mapping theorem](Examples/RiemannMapping.lean) |
| Exterior conformal maps | [Convergence of normalized maps and their inverses, including at infinity](Examples/PerezNormalizedExterior.lean) · [Convergence across the circle and continuity of the rotation number, III.3.23(ii)](docs/CHAPTER_III.md#exterior-convergence) |
| Integration currents | [Closedness and uniqueness](Examples/RegularStokesTheorem.lean) · [Weil divisors](Examples/RegularWeilCurrent.lean) · [Restriction](Examples/InducedRestriction.lean) · [Applications without resolution](docs/CHAPTER_III.md#integration-current) |
| Complex geometry | [Line bundles on the projective line](Examples/ProjectiveDegrees.lean) · [Smooth plane curves](Examples/SmoothPlaneCurves.lean) · [Serre duality](Examples/SerreDualityNoncompact.lean) |
| Triangulations and homology | [Curves](Examples/CurveTriangulations.lean) · [Products and diagonals](Examples/CurveProducts.lean) · [Smooth pairs](Examples/SmoothNeighborhoods.lean) · [Local contractibility and finite generation](Examples/ExampleCompactHomology.lean) |
| Blowups | [Universal property](Examples/UniversalBlowup.lean) · [Smooth centers](Examples/SmoothCenterGeometry.lean) |
| Principalization and resolution | [Coordinate monomials](Examples/MonomialSeparation.lean) · [Finite sequences](Examples/LocalBranchResolution.lean) · [Locally finite towers](Examples/ParallelResolution.lean) · [Local hypersurfaces and the gradient inequality](Examples/LocalHypersurfaces.lean) · [Finite stages](Examples/ResolutionStages.lean) |
| Every reduced complex space admits an ordered, locally finite resolution. | [III.2.72](ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean) · [Why a single tower indexed by ℕ can fail](Examples/NaturalTowerCounterexample.lean) |
| III.2.72 | [Compact singular locus](Examples/SamuelCompactResolution.lean) · [Near compact sets](Examples/CompactPartResolution.lean) · [Local factorizations](Examples/LocalResolutionFactors.lean) · [Gluing](Examples/LocalResolutionSNC.lean) · [Counterexample](Examples/NaturalTowerCounterexample.lean) · [One tower and two towers](Examples/LocalResolutionSeries.lean) |
| [IV.2](docs/JET_LIMIT.md) | [The plane example](Examples/PlaneCompletion.lean) · [Inverse limits and stalks](Examples/FiniteJetLimit.lean) |
| Germs and line bundles | [Finite jets and formal units](Examples/HolomorphicJets.lean) · [Ueda’s invertible sheaf](Examples/UedaComparison.lean) |
| Formal neighborhoods | [Strong 1-convexity](Examples/FormalLine.lean) · [Surfaces](Examples/RossiPrinciple.lean) · [Changing ideals](Examples/AdicInvariance.lean) · [Degree zero](Examples/GlobalSections.lean) · [Degree one](Examples/PowerClasses.lean) |
| Formal principle for line bundles | [Criterion](Examples/EllipticLine.lean) · [Kernel example](Examples/EllipticLineWitness.lean) · [Formal series](Examples/JetSeries.lean) · [Best constants](Examples/FlatBounds.lean) |
| Conjugacy of holomorphic germs | [Obstruction to extending a fixed jet, IV.8.11](docs/JETS_AND_AFFINE.md#obstruction) · [Resonant and nonresonant examples](Examples/SchroederJets.lean) |
| Ueda theory | [Linearization](Examples/UedaLinearization.lean) · [Finite type and growth](Examples/UedaFiniteType.lean) |
| Affine line bundles | [Koike–Ueda, V.4.10](docs/JETS_AND_AFFINE.md#affine) · [Exhaustion, constancy and Steinness](Examples/Koike410Applications.lean) · [Divisor norm at infinity](Examples/Koike410Scale.lean) |
| Elliptic suspensions | [Holonomy and type](Examples/UedaSuspension.lean) · [Small cycles](Examples/UedaSmallCycles.lean) · [Jets and metrics](Examples/UedaJetMetric.lean) |
| [Oka library](docs/OKA.md) | [Cartan A and B](Examples/OkaCartan.lean) · [Grauert](Examples/OkaGrauert.lean) · [Generic base change](Examples/OkaGeneric.lean) · [Hypercohomology](Examples/OkaHyper.lean) |

</details>

## Coverage

Chapters I and II develop tools from analysis, geometry and sheaf cohomology. Chapter III applies them to several complex variables, complex spaces, Riemann surfaces and [local dynamics](docs/CHAPTER_III.md#local-dynamics). Chapters IV and V cover selected topics in [formal complex spaces](docs/FORMAL_SPACES.md#formal-spaces), [Ueda theory](docs/UEDA.md) and [elliptic suspensions](docs/SUSPENSION.md).

| ANNS v1.2 | Lean-checked | Conditional | Partial | Definitions and notation | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Chapter I](docs/CHAPTER_I_LOOKUP.en.md) | 230 | 0 | 0 | 13 | 243 |
| [Chapter II and exercises](docs/CHAPTER_II_LOOKUP.en.md) | 107 | 0 | 0 | 27 | 134 |
| [Chapter III, §1](docs/CHAPTER_III.md) | 41 | 0 | 0 | 4 | 45 |
| [Chapter III, §2](docs/CHAPTER_III.md) | 168 | 0 | 0 | 39 | 207 |
| [Selected results in III §3](docs/CHAPTER_III.md#local-dynamics) | 25 | 0 | 1 | 3 | 29 |
| [Exercises III.1–3](docs/CHAPTER_III.md) | 3 | 0 | 0 | 0 | 3 |
| [Selected results in Chapter IV](docs/UEDA.md) | 34 | 0 | 22 | 16 | 72 |
| [Selected results in Chapter V](docs/UEDA.md) | 8 | 0 | 1 | 0 | 9 |
| **Total** | **616** | **0** | **24** | **102** | **742** |

**Lean-checked** means Lean verified the proof under the stated hypotheses. For III.1.37 this covers the mathematical content. **Conditional** counts main statements that take an [external theorem](docs/ASSUMPTIONS.md) as a hypothesis. **Partial** means only part of the original item has been formalized. Stronger variants may still need extra inputs.

Of the 209 numbered items in Chapter III §2, 168 have Lean-checked proofs and 39 are definitions or notation. The table excludes two items that link only to the notes.

For the geometric hypotheses and constructions, see [compatible triangulations](docs/CHAPTER_III.md#triangulations) and [locally finite resolutions of reduced complex spaces](docs/RESOLUTION.md).

All 12 indexed items labelled *Question*, *Problem* or *Conjecture* remain references to the original text only. We claim no research priority on these questions and intend no restriction on independent research or publication by others.

The table covers 29 of the 30 items in III §3. The [numbered index](docs/THEOREM_INDEX.md) also links to the lecture notes.

The finder has 766 Lean entries, including these 742 ANNS items, one [Riemann surface supplement](docs/RIEMANN.md) and [23 Oka results](docs/OKA_INDEX.md). The 135 lecture-only references and the [formula index](docs/CHAPTER_III_SUPPLEMENT.md) are counted separately. For instance, `III.2.202` concerns toroidal groups and `III.2.(202)` concerns intersection numbers.

## Search

[Search online](https://tkoike.com/lecture/komaba2026/?lang=en#lean) · [Download the offline finder](https://github.com/takayuki-koike-math/anns-lean/raw/refs/tags/v0.89.0/docs/search.html) · [Browse the numbered index](docs/THEOREM_INDEX.md)

[Examples using companion repositories](docs/PAPER_EXAMPLES.md) cover defining functions for singular curves, finite Ueda type and growth exponents, and nine successive blowups along a smooth plane cubic. Each example specifies its own environment and hypotheses and is separate from the catalog counts.

[Chapter I](docs/CHAPTER_I_LOOKUP.en.md) · [Chapter II](docs/CHAPTER_II_LOOKUP.en.md) · [Chapter III](docs/CHAPTER_III_LOOKUP.en.md)

Search by number (`III.2.165`), topic (`Ueda theory`) or Lean name (`theorem_2_165_B`). Choose a declaration to see its source, import and `#check` command. You can search the downloaded HTML offline.

Try `III.3.11` for the criteria for analytic circle conjugacy or `Pérez-Marco` for the existence of invariant compacta. Search for `periodic points`, `dense orbits` or `(266)` to study the dynamics on compacta constructed in III.3.18 and the comparison of rotation numbers.

Try `Siegel` or `優収束` to find [Siegel’s majorant theorem, II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225) on p. 207. Entries available only in the lecture notes link to the PDF. The lecture page may run an earlier version.

Search for `IV.2.9` for complex spaces as formal spaces, `IV.2.20` for germs and formal series, `IV.2.21` for inverse limits of jets, `IV.6.5` for Ueda’s invertible sheaf, `IV.6.15` for the formal principle, `(309)` for suspensions or `V.4.6` for finite type.

Search for `IV.8.11` to check whether a given conjugacy jet extends by one degree. For the Koike–Ueda theorem on holomorphic affine line bundles, search for `V.4.10`.

## Build and reuse

Use the [v0.89.0 release](https://github.com/takayuki-koike-math/anns-lean/releases/tag/v0.89.0) to reproduce these examples. Match the [Lean toolchain](lean-toolchain) in your Lake project and add this dependency to `lakefile.toml`.

```toml
[[require]]
name = "anns"
git = "https://github.com/takayuki-koike-math/anns-lean.git"
rev = "v0.89.0"
```

Keep the resulting `lake-manifest.json` to record the exact commit. For the [Cartan B example](#examples), run these commands in your project, then paste the first code block into a new Lean file. To run the proof with its context, use the [complete example file](Examples/OkaCartanSpaces.lean).

```sh
lake update anns
lake build ANNS.ChapterIII.OkaCartanSpaces
```

To use another result, find its module in the [search tool](#search) and run `lake build` with that module name. The sections below give the imports and `#check` commands for several common cases.

<details>
<summary>Ueda theory, formal neighborhoods and suspensions</summary>

For morphisms of [pointed germs](docs/FORMAL_SPACES.md#pointed-germs), see IV.1.13. For the [left adjoint to the reduced center functor](docs/FORMAL_SPACES.md#center-adjunction), see IV.1.14.

The [formal spaces guide](docs/FORMAL_SPACES.md#formal-spaces) covers coherence of the structure sheaf, Noetherian stalks and recovery of coherent modules from finite stages. [IV.2.16](docs/FORMAL_SPACES.md#formal-modules) gives global generation and higher cohomology vanishing when the zeroth stage is Stein. [IV.2.18–19](docs/FORMAL_SPACES.md#completion) construct the formal completion along a coherent ideal and prove that completion preserves short exact sequences of coherent modules.

A formal unit can lift to a holomorphic unit at every finite order without coming from a single holomorphic germ. See the [factorial series in IV.2.22 and IV.6.4](docs/ADIC_GERMS.md). [IV.6.5](Examples/UedaComparison.lean) constructs Ueda’s invertible sheaf from a line bundle whose restriction to the center is unitary flat.

Use [IV.8.13](Examples/UedaLinearization.lean) for linearization at infinite type under the stated normal bundle hypotheses. At positive finite type $m$, [V.4.6](Examples/UedaFiniteType.lean) gives a strictly plurisubharmonic function of growth $r^{-a}$ for each $a>m$ and a constancy theorem for plurisubharmonic germs of growth $o(r^{-b})$ for some $0<b<m$. For [elliptic suspensions](docs/SUSPENSION.md), see how to read the type from the return map.

For a compact reduced center, [IV.2.28](docs/FORMAL_SPACES.md#formal-cohomology) computes the cohomology of the completion as the inverse limit of the cohomology groups of finite jets. Use [IV.2.29](docs/FORMAL_SPACES.md#formal-kernel) to identify the kernel of formal restriction with the intersection of the kernels of restriction to finite jets. For the induced map on Picard groups see [IV.6.9](docs/FORMAL_SPACES.md#picard-completion).

To lift a prescribed jet by one order, use the Ueda class in [IV.8.1](docs/JETS_AND_AFFINE.md#defining-functions) for a defining system along a smooth compact curve in a surface, or [IV.8.8](docs/JETS_AND_AFFINE.md#comparison-jet-lifting) for a diagram admitting homogeneous corrections. [IV.8.11](docs/JETS_AND_AFFINE.md#obstruction) computes the obstruction to extending a fixed jet in Schröder’s equation. The all-orders nonresonant construction gives a formal conjugacy. Convergence requires a separate argument.

[Koike–Ueda’s theorem V.4.10](docs/JETS_AND_AFFINE.md#affine) applies to a holomorphic affine line bundle over a compact connected Kähler manifold when the linear part has torsion first Chern class and the bundle has no holomorphic section. Over a curve, the total space admits a smooth strictly plurisubharmonic exhaustion and is Stein. In base dimension at least two, no strictly plurisubharmonic function exists on the whole space. The same hypotheses suffice to [construct the compactification and the norm at infinity](ANNSUedaBridge/Koike410PCompactified.lean).

For Ueda theory, run `lake build ANNS.Ueda`. The package [includes the dependencies](docs/UEDA_SOURCES.md).

```lean
import ANNS.Ueda

#check ANNS.ChapterIV.JetTopology.Cylinder.Plane.remark_2_20
#check ANNS.ChapterIV.JetTopology.Cylinder.Plane.all_finite_not_joint
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage.completionIso
#check ANNS.ChapterIV.JetTopology.AnalyticLine.example_2_24
#check ANNS.ChapterIV.JetTopology.ComparisonLine.definition_6_5
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.theorem_6_15
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.proposition_2_23
#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.corollary_6_14
#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.surface_formal_principle
#check ANNS.ChapterIV.SmoothCurve.theorem_8_13
#check ANNS.ChapterIV.Suspension.suspension_309
#check ANNS.ChapterIV.Suspension.Data.remark_4_7_4_fixed
#check ANNS.ChapterV.theorem_4_6
#check ANNS.ChapterV.theorem_4_6_normalized
#check ANNS.ChapterV.theorem_4_6_little_o
#check ANNS.ChapterIV.Conjugacy.proposition_8_11
#check ANNS.ChapterIV.Conjugacy.proposition_8_11_germ
#check ANNS.ChapterV.Affine.theorem_4_10
#check ANNS.ChapterV.Affine.theorem_4_10_divisor
```

</details>

<details>
<summary>Analytic conjugacy on the circle · III.3.11</summary>

Consider orientation-preserving real analytic circle diffeomorphisms with a fixed irrational rotation number. Fix a strip of positive half-width. The Brjuno condition holds exactly when **every map in this class sufficiently close to the rotation on the strip** is analytically conjugate to it. The criterion for **every map in the class**, with no smallness restriction, is Herman’s condition. [Read the precise statements](docs/CHAPTER_III.md#herman-global).

```lean
import ANNSUedaBridge.HermanOptimal

#check ANNS.ChapterIII.Dynamics.remark_3_11_local_iff
#check ANNS.ChapterIII.Dynamics.remark_3_11_global_class
#check ANNS.ChapterIII.Dynamics.remark_3_11_optimal
```

</details>

<details>
<summary>Triangulations, deformation retractions and homology</summary>

**Homology of a compact analytic set ([III.2.56](https://tkoike.com/lecture/komaba2026/?lang=en&anns=compact_homology_2_56#lean)).** If $A$ is a compact analytic subset of a complex space, $H_q(A, \mathbb{Z})$ is finitely generated for every $q$. The ambient space may be singular. The final line uses only the hypotheses on the space and the subset, together with the degree $q$.

```lean
import ANNS.ChapterIII.CompactHomologyGeneral

noncomputable section

open Set
open ANNS.ChapterII.Ringed ANNS.ChapterIII ANNS.AlgebraicTopology
open ComplexGeometry ComplexGeometry.AnalyticGeometry

variable {R : LocRingSpC} {A : Set R.space}

example (h : IsComplexSpace R) (ha : AnalyticSubset R A)
    (hc : IsCompact A) (q : ℕ) : Module.Finite ℤ (IntegralSingularHomology A q) :=
  compact_homology_2_56 h ha hc q
```

[See the full example](Examples/ExampleCompactHomology.lean) · [Read the proof](ANNS/ChapterIII/CompactHomologyGeneral.lean)

**III.2.55–56.** Let A be an analytic subset of a pure-dimensional complex manifold and C an analytic subset of A. [`theorem_2_55_global`](ANNS/ChapterIII/WeierstrassComplexGlobal.lean) makes A and C subcomplexes of one ambient triangulation. [`analytic_pair_global`](ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean) gives arbitrarily small open neighborhoods of C **in A** that strongly deformation retract onto C. If A is compact, `compact_homology_global` proves finite generation of its integral singular homology in every degree. A [separate proof](Examples/ExampleCompactHomology.lean) works in arbitrary ambient complex spaces.

The original `theorem_2_55`, `analytic_pair` and `compact_homology` are still available. Pass [`real_triangulation`](ANNS/ChapterIII/WeierstrassGlobal.lean) as their first argument. See [the Chapter III guide](docs/CHAPTER_III.md#triangulations) for closed complex subspaces, curves and configuration spaces.

`lake build ANNS.ChapterIII.AnalyticNeighborhoodGlobal`

```lean
import ANNS.ChapterIII.AnalyticNeighborhoodGlobal

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry

#check real_triangulation
#check theorem_2_55_global
#check analytic_pair_global
#check compact_homology_global
```

For a smaller build, look up the specific module first. For instance, run `lake build ANNS.Riemann.Triangulation` for the [finite triangulation of compact Riemann surfaces](docs/RIEMANN.md).

```lean
import ANNS.Riemann.Triangulation

#check ANNS.Riemann.compact_riemann_triangulable
```

</details>

<details>
<summary>Principalization and resolution of singularities</summary>

**III.2.71 and (168).** Given a coherent ideal on a complex manifold that is nonzero on every connected component, `Marked.theorem_2_71` constructs a log resolution near any compact set. The effective divisor in (168) records the multiplicities. Use `Marked.principalization_input` for earlier lemmas taking `PrincipalizationInput`.

**III.2.72.** Use `Marked.Synchronization.theorem_2_72_ordered` from `ANNS.ChapterIII.SyncOrderedResolutionTheorem` for any reduced complex space. One proper modification is an isomorphism over the regular locus. Over each relatively compact open set it factors into finitely many blowups with smooth closed centers. If the singular locus is compact, the same map has a finite factorization on the whole space.

If each connected component of the singular locus is compact, `IdentityGluing.Neighbourhoods.resolve_compact_components` gives the additional option of one tower indexed by the natural numbers. See the [hypotheses and migration guide](docs/RESOLUTION.md) for other variants.

For principalization and resolution of singularities, pass the following module names to `lake build`.

```lean
import ANNS.ChapterIII.MarkedPrincipalizationInput
import ANNS.ChapterIII.TowerMixedComponents
import ANNS.ChapterIII.StableStrategy
import ANNS.ChapterIII.SamuelCompactResolution
import ANNS.ChapterIII.NaturalTowerCounterexample
import ANNS.ChapterIII.CompactPartResolution
import ANNS.ChapterIII.LocalResolutionSNC
import ANNS.ChapterIII.LocalResolutionSeries

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution

#check Marked.theorem_2_71
#check Marked.principalization_input
#check Marked.Samuel.compact_singular_resolution
#check Marked.CompactPart.finite_near
#check LocalBlowups.Compatible.log_singular
#check IdentityGluing.Neighbourhoods.resolve_compact_components
#check LocalBlowups.two_not_one
#check NaturalTower.Sheets.not_desingularizationInput
#check IdentityGluing.Neighbourhoods.mixed_components
#check Stationary.resolved_iff_settles
```

</details>

<details>
<summary>Look up imports from a local checkout</summary>

In a checkout of this repository, you can use Python 3.11 or later to look up imports before building.

```sh
python3 scripts/lookup.py IV.6.15 --lean --match Bundle.theorem_6_15
python3 scripts/lookup.py IV.6.14 --lean --match corollary_6_14
python3 scripts/lookup.py IV.8.13 --lean --limit 1
python3 scripts/lookup.py V.4.6 --lean --limit 3
python3 scripts/lookup.py IV.7.4 --lean --limit 1
python3 scripts/lookup.py III.2.71 --lean --match Marked.theorem_2_71
python3 scripts/lookup.py III.2.72 --lean --match theorem_2_72_ordered
python3 scripts/lookup.py III.2.72 --lean --match compact_singular_resolution
python3 scripts/lookup.py III.2.72 --lean --match CompactPart.finite_near
python3 scripts/lookup.py III.2.72 --lean --match Compatible.log_singular
python3 scripts/lookup.py III.2.72 --lean --match not_desingularizationInput
python3 scripts/lookup.py IV.2.24 --lean --match example_2_24
python3 scripts/lookup.py IV.6.5 --lean --match definition_6_5
```

</details>

## Verification and authorship

OpenAI Codex generated the Lean code under Takayuki Koike’s mathematical direction, often following the proofs in his notes. Koike relies on Codex’s explanations because he cannot yet read Lean independently. The correspondence between each formal statement and the lecture notes requires separate mathematical review.

With Git and Elan installed, run the following commands from the repository root to build the library, check the examples and audit the axioms. [Verification details](docs/VERIFICATION.md)

```sh
lake exe cache get
python3 scripts/verify.py
```

The [roadmap](docs/ROADMAP.md) lists remaining work. Please report discrepancies with the ANNS number and full Lean declaration name.

## Migration notes

The history was revised and the tags and releases from v0.61.0 through v0.80.0 have been withdrawn. If you used one of those versions, start from a fresh checkout of v0.89.0 and check the declarations and hypotheses used in your project.

**[Migrating applications of III.2.72](docs/RESOLUTION.md#migrating-earlier-applications).** Replace uses of `DesingularizationInput` with `theorem_2_72_ordered`. The old premise required a single tower indexed by the natural numbers for every space. It has a counterexample. The new theorem uses the local finiteness condition on p. 442 of the notes.

**Integration currents.** For III.2.100, use `Source.Direct.remark_2_100` and the [integrability condition on the regular locus](docs/INDUCED_RESTRICTION.ja.md). For the earlier change to `Integration.IsIntegral.formula`, see the [migration note](docs/CHAPTER_III.md#integration-current).

## Citation and license

Takayuki Koike, *ANNS Lean*, 0.89.0 (2026). Please include the commit ID, full Lean declaration name and ANNS v1.2 item number where applicable. See [citation metadata](CITATION.cff) and [contributing](CONTRIBUTING.md).

Copyright © 2026 Takayuki Koike. The software is licensed under the [Apache License 2.0](LICENSE). See [third-party notices](docs/THIRD_PARTY_NOTICES.md) for adapted code. The license does not cover the lecture notes or reference PDFs.
