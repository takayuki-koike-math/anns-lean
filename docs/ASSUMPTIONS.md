# Assumptions and trust boundaries

[日本語の要点](ASSUMPTIONS.ja.md) · [Numbered index](THEOREM_INDEX.md) · [Formal inputs and sources](external-inputs.json)

**No main result included from Chapter III §2 requires a theorem from the external input list.** Of 209 numbered items, 168 have Lean-checked proofs, 39 are definitions or notation and two refer only to the notes. The library now proves the [triangulation statement used in III.2.55](#real-analytic-triangulation). The hypotheses of [III.2.71 and (168)](#local-principalization) are those in the notes.

**[III.2.72](RESOLUTION.md) holds for every reduced complex space.** The ordered resolution uses only `IsComplexSpace R` and `Reduced R`. A [counterexample](#desingularization-tower) refutes the former input `DesingularizationInput`, which required a single tower indexed by the natural numbers for every space. If the connected components of the singular locus are compact, such a [single tower](../Examples/LocalResolutionSeries.lean) is available.

### How to read the list

This count concerns the main statements. A partial entry may still offer a stronger version with extra hypotheses. A theorem parameter does not appear in the output of `#print axioms`. Inspect the type with `#check` and compare it with the notes.

- [Compatible triangulations of analytic sets](CHAPTER_III.md#triangulations) allow a noncompact ambient manifold. The [finite triangulation of a compact Riemann surface](RIEMANN.md), the [Chapter I triangulation statement](#smooth-triangulation-status) and the [oriented triangulations used for integration](#smooth-oriented-triangulation) have different requirements.
- The optional [comparison with the fundamental class](#oriented-surface-triangulation) for III.2.141 takes orientation data. The degree map itself requires no such choice.
- For ordinary hypotheses such as properness or flatness in [Oka’s results](OKA.md), see the relevant declaration.
- [Formulas (202) and (203)](#smooth-oriented-triangulation) now have a construction of the required oriented cells. These formulas are outside the count of numbered entries.
- [III.2.57 and formula (164)](#local-principal-resolution) have a proof using analytic curves and another via principalization. [III.2.88](#singular-disk-criterion) includes a proof of the disk criterion at singular points.
- The [five results on currents of integration](CHAPTER_III.md#integration-current) previously derived from III.2.72 have direct proofs. The older implications from `DesingularizationInput` cannot establish the corresponding geometric conclusions.
- [III.2.100](#singular-restriction-model) uses induced volume on the regular locus. The version requiring a smooth proper model is still available.

### Scope of the dynamics and Ueda results

Both directions of [III.3.11](CHAPTER_III.md#herman-global) are available. The Brjuno and Herman criteria apply to all maps with the specified rotation number. The local criterion restricts to maps sufficiently close to the rotation on a fixed strip of positive width.

The finder marks 24 ANNS entries as partial. The [numbered index](THEOREM_INDEX.md) links to the scope and hypotheses for each entry. The [conormal power formula](FORMAL_SPACES.md#hypersurface-powers) covers codimension one. The [obstruction to lifting a specified defining system](JETS_AND_AFFINE.md#defining-functions) covers smooth compact curves in surfaces.

- For irrational θ, [`remark_3_12_unconditional`](../ANNSUedaBridge/BrjunoYoccoz.lean) proves both directions of the Brjuno–Yoccoz criterion in [III.3.12](CHAPTER_III.md#brjuno-yoccoz). The earlier [`remark_3_12`](../ANNSUedaBridge/QuadraticCriterion.lean) takes `Quadratic.FiniteEstimate θ` as a hypothesis. The new proof is independent of this estimate.
- [III.3.6](CHAPTER_III.md#circle-conjugacy) proves analytic conjugacy for orientation-preserving real analytic circle diffeomorphisms with a Diophantine rotation number.
- [III.3.18 and III.3.24](CHAPTER_III.md#siegel-compacta) use an admissible domain and the multiplier at the fixed point. For a real quadratic irrational angle, III.3.24 proves boundary contact. The proof of III.3.18 uses this result internally to construct a Siegel compactum for any angle.
- [III.3.23](CHAPTER_III.md#exterior-convergence) takes normalized exterior maps of the compact sets and of the filled limit as inputs. Part (i) gives convergence of the whole sequence and the inverses, including at infinity. Part (ii) adds holomorphic dynamics preserving the sets and converging locally uniformly on a common neighborhood. Given circle representatives, `lemma_3_23_ii` gives convergence across the circle and continuity of the rotation number. `common_annulus_exists` also constructs the representatives.
- [III.3.27 and III.3.30](CHAPTER_III.md#siegel-compacta) apply to each $K$ constructed in the proof of III.3.18 when the rotation angle $\theta$ is irrational. The hypothesis `DiscLimit f U θ K` records the existence of approximating angles and compacta whose filled limit is $K$. The proof derives the [rotation comparison (266)](../ANNSUedaBridge/PerezComparison266.lean) from this construction. Neither theorem asks the caller to supply the comparison.
- III.3.27 identifies the periodic set in $K$ as $\{0\}$. III.3.30 allows any exterior conformal map and any representative of its boundary values almost everywhere for normalized circle length. The [third example](../Examples/PerezBoundaryDynamics.lean) obtains both conclusions for the same $K$ from an admissible domain, the multiplier condition and irrationality of $\theta$.

[IV.2.7–11](FORMAL_SPACES.md#formal-spaces) use the intrinsic ideal of sections vanishing at every point. [IV.2.16](FORMAL_SPACES.md#formal-modules) assumes a Stein zeroth stage for Theorems A and B. For [IV.2.18](FORMAL_SPACES.md#completion), the ideal on the complex space is coherent and may be nonradical. [IV.2.19](FORMAL_SPACES.md#coherent-completion) gives exactness on coherent modules.

[Finite jets and stalks](JET_LIMIT.md) treats IV.2.1 and IV.2.21 for a fixed ambient space and ideal. See [jet functors](FORMAL_SPACES.md#jets) for maps between models. IV.2.4 gives the closed embeddings between finite thickenings. In IV.2.20, both rings are computed from the model of the line `w = 0` in ℂ². At the origin the map from the stalk of the completed sheaf to the completed local ring is injective and fails to be surjective. It is an isomorphism at an isolated point of the center.

IV.2.22 is partial. The inverse limit of structure sheaves, the failure of stalks to preserve that limit and the [divergent formal unit](ADIC_GERMS.md) are covered. The general comparison of jets for the marked ideal and for the intrinsic ideal is still outside this entry. [IV.2.25–26](FORMAL_SPACES.md#jets) concern morphisms and changes of model that respect the marked ideals. IV.2.24 treats both marked ideals on the line. IV.6.4 covers local triviality in manifolds and the divergent formal unit. IV.6.5 defines the Ueda invertible sheaf. Its restriction to the center is trivial, and a choice of frame requires further data.

The [formal principle guide](FORMAL_PRINCIPLE.md) explains the scope of IV.3.2–3 and IV.3.7 for coefficient cohomology, and IV.6.2–4 for line bundles in complex manifolds. The completion comparison IV.2.23 and the exceptional set theorem IV.6.15 are available under the hypotheses documented there.

Six other partial results concern the zero section of a unitary flat line bundle on a compact connected Riemann surface with a finite good cover by planar charts. See [IV.3.4 and (288)](JET_SERIES.md), [IV.3.5–6, IV.3.8–9 and (289)](FLAT_BOUNDS.md) and [IV.6.14](ELLIPTIC_LINE.md). The elliptic classification uses a trivial canonical class. The criterion for the formal principle in terms of the growth of the optimal constants works in arbitrary genus. These results do not provide the formal principle for an arbitrary embedded curve in V.3.4.

Other partial entries include IV.6.6–8, IV.8.3, IV.8.5, IV.8.7, IV.8.13 and V.3.4. See [suspensions and jets](SUSPENSION.md) and [smooth curves in surfaces](UEDA.md) for the hypotheses.

[V.4.7 and V.4.8](FORMAL_SPACES.md#primitives) use a compact Kähler center and chosen flat frames. For the normal jet in V.4.8, the caller supplies adapted patches, a defining system of order $\mu$ and a holomorphic 1-cochain with coboundary vanishing to order at least $k+1$, where $k\le\mu$. The prescribed version also takes a pluriharmonic primitive on the center. The basic version constructs one.

[IV.8.11](JETS_AND_AFFINE.md#obstruction) fixes a conjugacy through degree $n-1$ with derivative one for a germ of nonzero multiplier. The criterion for the next coefficient includes resonance. Nonresonance in every degree gives a unique formal conjugacy with the prescribed jet. This statement gives no convergence estimate.

[Koike–Ueda, V.4.10](JETS_AND_AFFINE.md#affine) takes holomorphic affine bundle charts over a compact connected Kähler base, a torsion integral first Chern class for the associated line bundle and absence of a holomorphic section. [The compactified version](../ANNSUedaBridge/Koike410PCompactified.lean) constructs the unitary frames, the compactification and the local formula for the norm at infinity (`InfinityCharts`) under these hypotheses. For a different embedding and norm, [supply their local data](../Examples/Koike410Scale.lean).

For example, IV.7.4 assumes a monic polynomial of degree $d\ge 2$ fixing zero, with irrational unit multiplier satisfying (256) for a specified $A>1$. These are hypotheses on the example. V.3.4 treats a smooth compact connected curve with a specified order-one system. In its conclusion about holomorphic triviality on a neighborhood, the formal principle for line bundles is an explicit hypothesis. The conclusion of formal triviality uses no such principle.

<a id="real-analytic-triangulation"></a>

### III.2.55 and applications of III.2.56

The library proves [`real_triangulation : RealTriangulation`](../ANNS/ChapterIII/WeierstrassGlobal.lean). [The proposition](../ANNS/ChapterIII/AnalyticTriangulation.lean) formalizes the part of [Lo1, §3, Theorem 2, p. 464] used for real analytic zero sets. In a Hausdorff second-countable space with the specified real analytic atlas of even real dimension, a finite family of such sets admits a triangulation in which each set is a union of open simplices.

**III.2.55.** [`theorem_2_55_global`](../ANNS/ChapterIII/WeierstrassComplexGlobal.lean) constructs a compatible triangulation of a pure-dimensional complex manifold R, an analytic subset A of R and finitely many analytic subsets of A. Neither R nor A needs to be compact. The induced triangulation of compact A is finite. For a [closed complex subspace](../ANNS/ChapterIII/WeierstrassClosedGlobal.lean), `theorem_2_55_closed_space` takes its presentation by a coherent defining ideal on R. An arbitrary singular ambient complex space need not come with such a presentation.

**III.2.56.** Under the same manifold hypotheses, [`analytic_pair_global`](../ANNS/ChapterIII/AnalyticNeighborhoodGlobal.lean) gives arbitrarily small open neighborhoods **in A** of an analytic subset C of A that strongly deformation retract onto C. Flat line bundles on C extend uniquely up to flat isomorphism to the same neighborhood. For compact A, `compact_homology_global` gives finite generation of integral singular homology in every degree.

**Existing code.** The earlier `theorem_2_55`, `analytic_pair` and `compact_homology` retain their first argument. Use `real_triangulation` for that argument. [`remark_2_56`](../ANNS/ChapterIII/AnalyticNeighborhood.lean) takes a compatible triangulation directly.

**Arbitrary ambient complex spaces.** [`compact_homology_2_56`](../ANNS/ChapterIII/CompactHomologyGeneral.lean) proves finite generation in all degrees for every compact analytic subset of a complex space using local contractibility and Mayer–Vietoris. The [examples](../Examples/ExampleCompactHomology.lean) also show local contractibility of analytic subsets, even without compactness.

**Separate constructions.** For the precise hypotheses and imports, see [III.2.55–56](CHAPTER_III.md#triangulations).

- If the ambient complex space has local dimension at most one everywhere, [`theorem_2_55_curves`](../ANNS/ChapterIII/CurveTriangulations.lean) gives the full compatible triangulation. Compactness, reducedness and connectedness are unnecessary.
- If only A has this dimension bound, [`remark_2_56_curves`](../ANNS/ChapterIII/CurveNeighborhoods.lean) triangulates A and gives all conclusions of III.2.56 on A. It does not triangulate an arbitrary higher-dimensional ambient space.
- In a finite power of a complex curve the [product construction](../Examples/CurveProducts.lean) gives the full ambient triangulation for closed loci determined by coordinate equalities and membership in a locally finite family of analytic subsets of the curve. Arbitrary analytic subsets of a product are outside this result.
- [Affine arrangements and open configuration spaces](../Examples/AffineDomains.lean) give further cases. They include finite families of complex affine subspaces restricted to an arbitrary open domain, and permutation-invariant open configuration domains on curves with the stated conditions on the family of subsets.
- On any open subset of ℂᵏ, [`MixedPolynomialSystem.theorem_2_55`](../ANNS/ChapterIII/WeierstrassMixedSystem.lean) handles the common zero set of a finite system of complex polynomials together with finitely many subsets cut out by further polynomial systems.
- [`analytic_pair_smooth`](../ANNS/ChapterIII/SmoothNeighborhoods.lean) gives the neighborhood conclusion for smooth A and C, each of pure dimension.

<a id="local-principal-resolution"></a>

### III.2.57 and formula (164)

[`GradientGraph.theorem_2_57`](../Examples/GradientWithoutResolution.lean) proves the Łojasiewicz gradient inequality on real Euclidean spaces. `GradientGraph.formula_164` treats arbitrary finite-dimensional real normed spaces. The proof works at critical points and uses complexification and analytic curves. It requires neither principalization nor resolution.

For the [proof via principalization](../Examples/GradientFromResolution.lean), [`PrincipalResolution n`](../ANNS/ChapterIII/PrincipalResolution.lean) describes the monomial form of a holomorphic germ on a local modification. [This example](../Examples/LocalHypersurfaces.lean) supplies it in every dimension from III.2.71 with `GradientBridge.principal_resolution Marked.principalization_input n`. The alternative proof therefore needs no external principalization theorem.

<a id="local-principalization"></a>

### III.2.71 and formula (168)

[`Marked.theorem_2_71`](../ANNS/ChapterIII/MarkedLogResolution.lean) starts with a coherent ideal I on a complex manifold X, nonzero on each connected component, and a compact subset K. On a neighborhood U of K it constructs a finite sequence of blowups with smooth closed centers above the locus where I is not the unit ideal. The composite π has smooth source and is a proper modification, biholomorphic off that locus.

[Formula (168)](../ANNS/ChapterIII/LogResolution.lean) identifies the ideal generated by pullbacks of sections of I with the ideal of a unique effective Cartier divisor on this resolution. The equality preserves multiplicities. The support of the divisor together with the exceptional locus has simple normal crossings.

For older statements taking [`PrincipalizationInput`](../ANNS/ChapterIII/PrincipalizationInput.lean), pass [`Marked.principalization_input`](../ANNS/ChapterIII/MarkedPrincipalizationInput.lean). For a compact support, `Marked.compact_support` gives a finite sequence on all of X. There is no global finiteness claim for arbitrary noncompact support.

The [order criterion and controlled transform](../Examples/MarkedTransform.lean) and [Giraud’s lemma and maximal contact](../Examples/MarkedContactTheorem.lean) can also be used separately. The following special cases give more control over the centers or allow noncompact sets.

On a [smooth curve](../Examples/CurvePrincipalization.lean), the identity map gives a log resolution with no blowups. This preserves multiplicities in (168).

On [surfaces](SURFACE_RESOLUTION.ja.md), [`surface_2_71`](../ANNS/ChapterIII/SurfaceLogResolution.lean#L38) constructs the log resolution by finitely many point blowups, with simple normal crossings including the exceptional locus. It suffices that the ambient dimension be two where the prescribed compact set meets the support of the ideal. For the effective divisor in (168) alone, [`surface_168`](../ANNS/ChapterIII/SurfaceSequenceNear.lean#L68) requires this dimension condition only at nonprincipal points in the compact set.

In any dimension, [`smooth_2_71`](../ANNS/ChapterIII/CenterIdealResult.lean#L51) gives a log resolution near a set K by a single blowup along the support S. The coherent ideal must be nonzero on each connected component of the complex manifold. At every point of K ∩ S it needs smoothness of S and the [local multiplicity condition](SMOOTH_CENTER_GEOMETRY.ja.md) `RegularCenter.Test` for some m. In particular, the condition holds when the stalk is a power of the vanishing ideal of S. These hypotheses suffice for the conclusion of (168), including the effective divisor and simple normal crossings.

For [monomial ideals](MONOMIAL_PRINCIPALIZATION.ja.md), [`monomial_2_71`](../ANNS/ChapterIII/MonomialPullResolution.lean#L87) uses a different hypothesis. The ideal sheaf is locally finitely generated on a complex manifold. A finite labelled simple normal crossings family and a single finite nonempty table of exponents must present the ideal at every stalk. Under those hypotheses `Presented.resolve` constructs a global log resolution, and (168) holds near any subset. This proof does not supply such a presentation for an arbitrary coherent ideal.

For a [monomial presentation near a set K](MONOMIAL_SEPARATION.ja.md), [`chart_2_71`](../ANNS/ChapterIII/MonomialSystemLocal.lean#L86) only needs the stalkwise equations at the points of K. The same chart and the same nonempty family of coordinate monomials must work there. Dickson’s lemma reduces even an infinite family to finitely many monomials.

<a id="desingularization-tower"></a>

### III.2.72

[`Marked.Synchronization.theorem_2_72_ordered`](../ANNS/ChapterIII/SyncOrderedResolutionTheorem.lean) constructs one proper modification with smooth source. It is an isomorphism over the regular locus, and the reduced inverse image of the singular locus has simple normal crossings. Over each relatively compact open subset, the restriction is a finite composite of blowups with smooth closed centers in the order induced by the global labels. A compact singular locus gives a finite composite on the entire space. See the [resolution guide](RESOLUTION.md) for explicit imports and the factorization that keeps only non-isomorphisms.

If **each connected component of the singular locus** of a reduced complex space is compact, [`IdentityGluing.Neighbourhoods.resolve_compact_components`](../Examples/LocalResolutionSeries.lean) constructs one tower indexed by the natural numbers. The resulting proper modification has smooth source, is an isomorphism over the regular locus and has simple normal crossings over the singular locus. The singular locus itself may be noncompact. There is no common bound on dimension or on the lengths of the componentwise resolutions in the hypotheses. Use `desingularize_compact_components` for finite factorizations over relatively compact open sets.

On the [counterexample surface](../Examples/LocalResolutionDifference.lean), `LocalBlowups.strict_difference` gives a proper modification with smooth source and finite factorizations over relatively compact open sets. The singular locus of the surface is connected and noncompact. [`two_not_one` and `essential_limit`](../Examples/LocalResolutionSeries.lean) show that two successive towers suffice, a single tower cannot suffice and the first limit is essential.

[`Marked.CompactPart.finite_near`](../Examples/CompactPartResolution.lean) constructs a finite log resolution on a single neighborhood of an arbitrary compact subset of a reduced complex space. Both the space and its singular locus may be noncompact. A [local factorization](../Examples/LocalResolutionFactors.lean) describes **one fixed proper modification** over relatively compact open sets.

[`LocalBlowups.Compatible.log_singular`](../Examples/LocalResolutionSNC.lean) glues local log resolutions given a directed open cover and compatible final maps. Existence on each open set alone does not give the required agreement. The ordered theorem constructs compatible restrictions directly.

[`Marked.Samuel.compact_singular_resolution`](../Examples/SamuelCompactResolution.lean) constructs a finite resolution of a reduced complex space with compact singular locus. The map is an isomorphism over the regular locus and the inverse image of the singular locus has simple normal crossings. The ambient space may be noncompact. Use `compact_resolution` for compact spaces.

The [old proposition](../ANNS/ChapterIII/DesingularizationInput.lean) required a single global tower indexed by the natural numbers for **every** reduced complex space. [`NaturalTower.Sheets.counterexample` and `not_desingularizationInput`](../ANNS/ChapterIII/NaturalCounterexample.lean) disprove that requirement. The theorem in the notes only requires local finiteness over relatively compact open sets. The [stationary resolution criterion](STATIONARY.md) remains valid for a specified sequence satisfying its hypotheses.

The [dependency audit](../Verification/NaturalInputAudit.lean) distinguishes **21 implications from the false premise** from three declarations proving its negation under various hypotheses. Those implications provide no geometric conclusions. They are marked for compatibility in the CLI and finder. See the [replacement guide](RESOLUTION.md), [full list](NATURAL_TOWER_COUNTEREXAMPLE.ja.md) and `refuted_inputs` in [external-inputs.json](external-inputs.json). The recommended results at III.2.96, 98, 99, 103, 139, 142 and 144 do not use this premise.

The following cases include construction of the tower.

- [`Marked.hypersurface_near_2_72`](../ANNS/ChapterIII/MarkedHypersurfaceDropResolution.lean) applies when the singular locus is compact and a single open neighborhood of it admits a closed embedding as a hypersurface in a complex manifold.
- [`locally_hypersurface_components`](../ANNS/ChapterIII/TowerLocallyHypersurface.lean) works when each connected component of the singular locus is compact and the space admits a hypersurface presentation near each singular point. The ambient manifold can vary, and the singular locus as a whole need not be compact.
- [`mixed_components`](../ANNS/ChapterIII/TowerMixedComponents.lean) allows each singular point x to have local dimension at most one, a normal crossings model, or a local hypersurface presentation **and** a compact connected component of the singular locus containing x. Thus the first two cases also apply on noncompact components. [`isolated_hypersurfaces`](../ANNS/ChapterIII/TowerMixedResolution.lean) is the special case of a discrete singular locus and hypersurface models everywhere on it.

[`by_components`](../ANNS/ChapterIII/TowerComponentResolution.lean) requires a resolution on some open neighborhood of each connected component of the singular locus. [`connected_test`](../ANNS/ChapterIII/TowerConnectedTest.lean) reduces the problem to open subspaces with nonempty connected singular locus. For a discrete singular locus, [`isolated_germs`](../ANNS/ChapterIII/TowerMixedResolution.lean) takes a finite sequence reaching a smooth source near each singularity. All three criteria still require local resolution data. See the [examples](../Examples/LocalHypersurfaces.lean).

On a reduced complex space, [`existence`](../ANNS/ChapterIII/BlowupGluingExistence.lean#L31) constructs the [universal blowup](UNIVERSAL_BLOWUP.ja.md) for a locally finitely generated ideal that is the unit ideal on a dense open set. This supplies individual steps for chosen centers.

For [reduced spaces of local dimension at most one](CURVE_RESOLUTION_TOWER.ja.md), [`normalization_tower`](../ANNS/ChapterIII/CurveTowerResolution.lean) factors the given normalization map into a locally finite tower of point blowups. The construction allows infinitely many singularities. A compact singular locus gives a finite sequence globally.

For [spaces with normal crossings](PARALLEL_RESOLUTION.ja.md), [`unlabelled_2_72`](../ANNS/ChapterIII/ParallelLocalModel.lean) needs no global labels or common ambient manifold. There is no uniform bound on dimension or branch count in the hypotheses. The resolution is an isomorphism over the regular locus, and the entire inverse image of the singular locus has simple normal crossings.

For a specified set K, [`near_set`](../ANNS/ChapterIII/ParallelLocalModel.lean#L57) needs local models only on the intersection of K with the singular locus and produces a resolution on an open neighborhood of K. For [finite bounds](LOCAL_BRANCH_RESOLUTION.ja.md), [`bounded_2_72`](../ANNS/ChapterIII/LocalCrossingResolution.lean#L81) gives at most n blowups when at most n + 1 branches meet at each point. The general construction for normal crossings gives a locally finite sequence.

### III.2.96, 98, 99, 103 and 139 on currents of integration

For **III.2.96**, [integration over the regular locus](../Examples/RegularIntegration.lean) in formula (172) converges absolutely. The proof of [closedness](../Examples/RegularStokesTheorem.lean) works in arbitrary dimension. It controls the error from cutting off near the singular locus. The predicate `Integration.IsIntegral` records the resulting integral directly. See the [migration note](CHAPTER_III.md#integration-current) if you used `IsIntegral.formula`.

The [Weil divisor construction](../Examples/RegularWeilCurrent.lean) in **III.2.98** uses a locally finite sum of integration currents. Applied to the divisor of a holomorphic function that is not identically zero on any connected component, it gives the Lelong–Poincaré formula in **III.2.99** via [`theorem_2_99_direct`](../ANNS/ChapterIII/DirectLelongPoincare.lean#L70). The currents of prime divisors also give the [Siu decomposition](#siu-rational-levels) in **III.2.103**.

In **III.2.139**, [`lemma_2_139_direct`](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L54) constructs the divisor current internally and identifies its class with the image of the real first Chern class. Use [`formula_195_direct`](../ANNS/ChapterIII/DirectDivisorRepresentative.lean#L47) for the local formula. The [variants](../Examples/DivisorMetrics.lean) `formula_195` and `lemma_2_139` accept a given current. The old `general_existence` takes the refuted input.

<a id="singular-restriction-model"></a>

### III.2.100 · Restriction to a singular analytic subset

For a positive closed (1,1)-current and a pure p-dimensional analytic subset A of an n-dimensional complex manifold (1 ≤ p ≤ n), use [`remark_2_100`](../ANNS/ChapterIII/RegularLocusWedge.lean#L89). The condition [`Source.Direct.AdmissibleAlong`](INDUCED_RESTRICTION.ja.md) asks for local integrability of potentials with respect to the induced volume on the regular locus of A, including across singularities. The proof constructs the integration current of A and the restriction. The uniqueness quantifier concerns the integration current. The local currents describing the restriction agree on overlaps.

The [older construction](POTENTIAL_PULLBACK.ja.md) uses `Source.AdmissibleAlong` with a smooth proper model. This variant is still available. For a holomorphic map between manifolds the local potentials must be integrable after composition.

<a id="singular-disk-criterion"></a>

### III.2.88 and the maximum principle

The [Fornæss–Narasimhan disk criterion](../Examples/FornaessNarasimhan.lean) holds on every complex space in the library, including singular and nonreduced spaces. For an upper semicontinuous function with values in ℝ ∪ {−∞}, `DiskExtension.theorem_2_88` proves that plurisubharmonicity is equivalent to subharmonicity after pullback along every holomorphic map from the unit disk.

The [earlier formulation](../Examples/HolomorphicDiskCriterion.lean) takes [`SingularDiskInput`](../ANNS/ChapterIII/DiskCriterionSingular.lean) as an argument. This is the local extension at a singular point of a reduced model from [FN] and [GPR, Chapter V, Theorem 1.5]. `DiskExtension.singular_disk_input` proves it by induction on the degree of a local projection, interpolation and approximation. See the [proof guide](FORNAESS_NARASIMHAN.ja.md).

The [maximum principle and constancy](../Examples/ComplexMaximumPrinciple.lean) in III.2.90–91 use finite projections and decreasing approximation. In the [compact connected example](../Examples/Potentials.lean), `DiskExtension.singular_disk_input` supplies `fn` after importing `ANNS.ChapterIII.FornaessNarasimhan`.

<a id="siu-rational-levels"></a>

### III.2.103 and Siu decomposition

[`SiuLevels.theorem_2_103_loci`](../Examples/SiuAnalyticity.lean) gives analyticity of the upper level sets of Lelong numbers of a positive closed (1,1)-current for every positive real threshold. The rational-threshold assumption in the earlier [comparison lemma](../Examples/SiuPotentialComparison.lean) is now proved. See the [proof guide](SIU_ANALYTICITY.ja.md) for the use of multiplier ideals.

Use [`theorem_2_103_direct`](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L39) for decomposition and uniqueness in arbitrary positive complex dimension. The series in [formula (175)](../ANNS/ChapterIII/DirectSiuDecomposition.lean#L44) converges weakly and is absolutely summable on each test form. The variants `theorem_2_103_sources` and `theorem_2_103_terms` take proper models for the prime divisors or integration currents, respectively. The older `theorem_2_103_general` uses the refuted input.

<a id="global-regularization"></a>

### III.2.113 and III.2.135 on singular metrics

[`MetricRegularization.regularization_input`](../ANNS/ChapterIII/MetricGlobalApproximation.lean) constructs the approximation used in [De1, Theorem 9.1, pp. 504–505] and controls the curvature error. For the estimate and vanishing theorem, assume that the Kähler manifold admits a smooth plurisubharmonic exhaustion and the singular line bundle metric has a continuous positive lower bound on curvature in the sense of currents.

Use [`estimate_187` and `nadel`](../Examples/MetricSmoothApproximation.lean) for the conclusions of III.2.113 and III.2.135. Both use that approximation internally. The earlier [estimate](../Examples/SingularHormander.lean) and [vanishing](../Examples/NadelTheorem.lean) lemmas still accept `RegularizationInput` explicitly. The [coherence theorem](../Examples/NadelManifold.lean) in III.2.134 is independent of that argument.

<a id="oriented-surface-triangulation"></a>

### III.2.141 and the optional comparison with a fundamental class

The [triangulation theorem](RIEMANN.md) supplies a triangulation of a compact Riemann surface. To evaluate the integral first Chern class on a fundamental class, the general construction takes an ordered triangulation and [`ANNS.ChapterIII.SurfaceDegree.Orientation`](../ANNS/ChapterIII/SurfaceEdgeIncidence.lean) on its open stars. This structure records dimension, nonempty faces, face signs, cancellation at each edge and connectivity of adjacent faces. Matching this choice with the complex orientation is a separate step.

[Direct integration](../Examples/CurveGeometricIntersection.lean) gives the surjection in III.2.141 and the classification of line bundles on the projective line without choosing a triangulation. Formulas (196)–(199) have integral versions with the same independence. With orientation data, [the period construction](../Examples/CurveDegree.lean) also identifies the kernel with Pic⁰. A compatible orientation is still an explicit argument to this comparison.

<a id="smooth-oriented-triangulation"></a>

### Formulas (202) and (203) on intersection numbers

For a compact Hausdorff complex manifold of pure dimension n, [`IntersectionCup.Triangulable A (2*n)`](INTEGRAL_INTERSECTION_NUMBERS.ja.md) asserts that every open cover admits a subordinate finite smooth oriented triangulation. The required data include face compatibility, opposite signs along common faces, orientation in charts, coverage and a choice of a cover element containing the closed star of each vertex. [`triangulable_of_pure`](../ANNS/ChapterIII/CupTriangulable.lean) proves this proposition under the stated manifold hypotheses. Given `b : A.Pure n`, use `triangulable_of_pure b` as the argument to the existing comparison theorems. The topological triangulation of compact Riemann surfaces and the analytic compatibility in III.2.55 address different requirements.

[`IntersectionCup.pairing`](../Examples/IntegralIntersectionNumbers.lean) applied as `pairing b (triangulable_of_pure b)` gives a symmetric integer-valued multilinear pairing on the Picard group. Lean proves the equality with the integral of the product of normalized curvature forms and the evaluation of the integral cup product of first Chern classes on the fundamental cycle. With a particular sufficiently fine triangulation, `formula_202_ordinary` and `formula_203_ordinary` prove the comparison directly.

To choose a single subdivision for all the factors, import `ANNS.ChapterIII.CupTriangulatedComparison`. Given an open cover, [`pairing_ordinary_cells`](../ANNS/ChapterIII/CupTriangulatedComparison.lean) supplies a subordinate decomposition that works for every tuple of line bundle classes. The analogous formulas for curvature integrals are `formula_202_cells` and `formula_203_cells`.

The [supplement](CHAPTER_III_SUPPLEMENT.md) lists both formulas. The [registry](external-inputs.json) records the former hypothesis under `discharged_inputs`. Numbered entries III.2.202 and III.2.203 concern holomorphic line bundles.

### Formulas and numbered entries

Use parentheses for the exceptional multiplicities in the cusp example, III.2.(169). The separate numbered result III.2.169 gives Grauert’s direct image theorem.

In the [supplement](CHAPTER_III_SUPPLEMENT.md), `III.2.(164)` through `III.2.(168)` refer to the gradient estimate, local frames, the exceptional multiplicity, pushforward and the resolved ideal. The numbered items `III.2.164` through `III.2.168` concern, respectively, vanishing ideals, Oka–Cartan, the topology of sections, Oka’s third coherence theorem and normalization of a cusp. All five numbered items are included. Formula (174) concerns Lelong numbers, while [III.2.174](../ANNS/ChapterIII/CartanSerreNumber.lean) concerns Cartan–Serre finiteness.

## Earlier releases

The following notes describe assumptions at the time of each release. For this version, see the [current table](#assumptions-and-trust-boundaries).

**v0.55.0 adds III.2.1–26.** The point blow-up in III.2.15 requires positive local dimension at its center. In dimension one the projection is an isomorphism. III.2.20 constructs the Chern connection for a given smooth Hermitian metric. Existence of such a metric and the de Rham comparison in III.2.22 use a Hausdorff, paracompact base. The integral in III.2.25 uses the complex orientation on the projective line. See the [Chapter III guide](CHAPTER_III.md) for conventions and examples. No new external mathematical hypothesis is registered for this release.

**v0.54.0 covers the numbered entries of Chapter III §1.** For III.1.18–19 the weak condition is local square integrability with vanishing weak antiholomorphic derivatives. The conclusion gives a unique holomorphic representative. Equality everywhere with the original function follows under continuity. III.1.6 compares positivity at the two endpoint degrees. See the [scope of each entry](CHAPTER_III_LOOKUP.en.md). No new external mathematical hypothesis is registered for this release.

**v0.53.0 incorporates the selected Oka proofs as Lean source.** The proof of III.1.41 applies the included `Oka.AnalyticSheaf.oka_first` through the equivalence of coherence conditions in III.1.36. The [Chapter III guide](CHAPTER_III.md) distinguishes results about germs from estimates on a fixed domain. No external mathematical proposition is added as an assumption in this selection. For III.1.37 the scope covers the mathematical statements only.

**v0.52.0 adds no external mathematical inputs.** II.3.65 and II.3.73 use the actual sheaves of forms and currents in the setting of Chapter I. The theorems take the manifold and flat cocycle as parameters. The current statements use an oriented atlas, and those involving LF stages use a compact exhaustion. The [scope guide](CHAPTER_II_052.md) lists the comparisons and their hypotheses. Neither a triangulation theorem nor an assumed comparison theorem is used to obtain these resolutions. The paragraphs below record earlier stages.

**v0.51.0 uses no external mathematical inputs.** The comparison and Leray theorems are proved in the library. II.3.80 identifies the connecting map on lifts, including lifts after refinement. The neighborhood theorem in II.3.113 requires only compactness and pairwise ambient separation on the subset. The [scope guide](CHAPTER_II_051.md) distinguishes incomplete geometric applications from these theorems. Older paragraphs record the situation at each release.

**v0.50.0 has no registered external mathematical inputs.** See the [Chapter II scope guide](CHAPTER_II_050.md). The comparison results for II.3.65 and II.3.73 specify their local resolution hypotheses. II.3.74 uses compact supports inside an open of the ambient space. II.3.79 proves the comparison in degree zero. The higher-degree implication in Exercise II.3(v) displays the required Leray comparison as an explicit argument. No assumption that this comparison exists is installed in the library.

**v0.49.0 uses no registered external mathematical inputs.** For I.7.7 the genus is supplied by a polygon description or a homotopy equivalence. The identification and the group presentation are proved. The independent classification of compact orientable surfaces is outside this calculation. I.7.37 takes triangulability as in the text and proves independence of the triangulation. I.8.66 requires no triangulation. I.9.4–7 include the distributional identity and both implications of the positivity criterion. See the [Chapter I guide](CHAPTER_I.md) and the [verification record](VERIFICATION.md). Earlier versioned notes describe their respective releases.

**v0.43.0:** General nontrivial flat form/LF-current integration, the actual scalar ordinary period isomorphism, integer smooth/ordinary homology, arbitrary-coefficient good-cover Čech comparison and local parallel gauges are proved without a comparison, subdivision, smoothing, primitive or gluing input. Compact finite-dimensional integral duality has an explicit triangulation or finite topological good-cover hypothesis. The original C-infinity and compact-support LF quotient topologies are identified on compact bases. Triangulation existence remains authorized but uninstantiated as a global assertion. Zero mathematical inputs are active. [Precise scope](I8_GENERAL_DE_RHAM_PROGRESS.md). Older versioned sections are historical.

**v0.42.0:** Actual local/global nontrivial flat-bundle integration, native LF chart equivalences, three Mayer–Vietoris sequences, all-degree native good-cover de Rham/Cech comparison and global ordinary singular H^0 are proved. Geometric hypotheses on supplied chart-subordinate good covers are explicit; no existence claim or comparison theorem is installed as an external mathematical input. Smooth triangulation remains authorized but uninstantiated. [Precise scope](I8_CURRENT_COMPARISON_PROGRESS.md). Older versioned sections are historical.

**v0.41.0:** General finite-rank flat I.8.52 integration and the all-degree Euclidean de Rham/Cech comparison are proved. Both directions of fixed-support gauge continuity and actual LF continuity are proved, as are actual integration and sign compatibility. No new mathematical input is active. [Current scope and remaining work](I8_CURRENT_COMPARISON_PROGRESS.md). Later versioned sections retain their historical scope.

## Current state

The latest I.8 trust boundary is recorded in [v0.45.0 scope and remaining hypotheses](I8_ELLIPTIC_HODGE.md). Versioned sections below preserve the scope at the corresponding historical increment.

The [registry](external-inputs.json) lists all active inputs for Chapter III. The separate [general smooth triangulability result](#smooth-triangulation-status) remains pending. The former Lee D.5 premise is proved in the positive finite-order autonomous form required by ANNS, and I.4.17–I.4.19 no longer take it as a parameter. The registry retains its source provenance and former uses under `discharged_inputs`. Standard assumptions such as completeness, graph connectivity and Noetherianity remain ordinary explicit theorem hypotheses.

[The axiom audit](../Verification/AxiomAudit.lean) runs Lean’s `collectAxioms` on the `ANNS`, `Oka` and `SiegelMajorant` namespaces. It also includes declarations from the Siegel modules by module name, so the Siegel subtotal includes generated auxiliaries. This subtotal is part of the ANNS count.

The audit permits only `propext`, `Classical.choice` and `Quot.sound`. It rejects `sorryAx`, extra global axioms and executable reduction axioms. `scripts/verify.py` also scans the mathematical source and examples for proof placeholders, `axiom`, `unsafe` and `native_decide`.

The kernel verifies the **formal proposition that was written**. Correspondence to ANNS is a separate mathematical review recorded in [coverage.json](coverage.json), including changes of representation and missing clauses. No automatic coverage percentage is a substitute for that review.

The I.2.4 entry is now **proved** from the eigenvalue-count definition of signature. `HermitianSignature.HasLorentzSignature` means one positive eigenvalue and no zero eigenvalues. The spectral theorem proves that exactly one coordinate is positive and all remaining coordinates are negative, then supplies the required coordinate change. The entry point accepts a Hermitian form and any chosen finite basis; it does not require a separate normal-form witness. A proved transpose bridge reconciles the matrix convention with the book's convention. The general unnumbered assertion that signature is independent of every basis change (Sylvester's law of inertia) is not claimed as a separate theorem here, nor used as an unproved input.

Exercise I.2 proves continuity of the decreasingly ordered eigenvalues, including multiplicities, by restricting the proper coefficient map to the closed set of ordered real roots. For a varying positive definite weight, it proves continuity of the positive square root and its inverse, then conjugates the Hermitian matrix. No continuous choice of eigenvectors is assumed.

The topology exercises reuse mathlib's metric, compact-set, semicontinuity, Urysohn, and partition-of-unity interfaces. Where the book's presentation differs, the library proves the bridge, for example the infimum definition of Hausdorff distance. The compact-cover arguments and the noncompact counterexamples are proved explicitly. There are no additional accepted topology inputs.

The new I.1.3 root-space interface uses a quotient of ordered tuples. Equality in that quotient is proved equivalent to permutation of root lists, and its decoded multiset is proved equal to the polynomial's roots. No arbitrary continuous ordering of roots is assumed.

## Algebra and homological algebra

The I §5 additions use no new mathematical inputs. I.5.5 constructs an actual projective resolution and computes mathlib `Tor'`; I.5.6–8 use derived-category `Ext` and its exact sequences. No Tor/Ext value or structure-theorem conclusion is silently assumed. I.5.9 does not impose finite-dimensionality.

I.5.10 is now proved in its full linear form over any infinite field: the fixed algebra generators are used, algebraic independence is proved, and the number of parameters is identified with the fraction-field transcendence degree. I.5.13 has explicit direct-sum identifications for both ring and module, their grading and action, R/I-algebra generators, and finiteness results. Neither result is an accepted input. I.5.16 now proves the weighted Hilbert–Serre identity, with an integer-polynomial numerator, for the actual dimension series. Its proof uses genuine homogeneous kernels and quotient components, rank-nullity and Noetherian induction on the number of operators; it does not take the rationality identity as an input. I.5.17 supplies that identity internally before applying mathlib's coefficient-polynomial result. I.5.18 includes actual monomial bases, the binomial dimension count, the Hilbert series, the denominator-root-multiplicity certificate for its pole, the Krull dimension and the explicit prime chain. I.5.19 derives the UFD converse using the height/coheight inequality and height-one primality. No additional algebraic inputs are registered.

I.5.11 uses `MvPolynomial PUnit C` for the source polynomial ring, with an explicit equivalence to `Polynomial C` carrying the variable ideal to `(X)`. This representation choice does not add a mathematical premise.

## Functional analysis

I.6.1–3 preserve the non-Hausdorff TVS convention. The positive-real absorption condition and the proper Cauchy filter-base definitions are explicit, with proved bridges to mathlib. I.6.6 follows the Appendix's example on `lp (fun _ : Nat => Complex) 2`: a functional with `f(e_k)=k` is extended algebraically and proved discontinuous; its kernel is a nonclosed hyperplane. The use of choice in that extension is covered by the standard `Classical.choice` foundation, not a new mathematical input.

I.6.8 uses the continuous-dual restriction-surjectivity hypothesis stated in ANNS. It constructs the continuous projection and its closed kernel; the hypothesis is not a new accepted theorem. The final [Wh] Banach-space example in I.6.7 remains unimplemented and is not assumed. Exercise I.5 is proved using actual smooth sphere curves and integration currents; no Lelong–Poincare input is required.

## ODE flow regularity

The former registry ID is `lee-jo2-d5-flow-regularity`. The specification [`ANNS.Inputs.FlowRegularity`](../ANNS/ChapterI/FlowRegularity.lean) is now proved by `ANNS.Inputs.flowRegularity`.

Source: John M. Lee, *Introduction to Smooth Manifolds*, second edition (2013), Theorem D.5, printed p. 667 / local PDF p. 681. ANNS invokes it after I.4.18 and in Appendix p. 814. The exact formal scope is joint Ck regularity, for every positive finite k, of autonomous time flows in finite-dimensional real normed spaces on their whole open domain. Applying all finite orders proves the smooth case. Lee's broader k=0 locally Lipschitz formulation is not claimed as the statement of this theorem.

The proof supplies Ck nonlinear superposition in the uniform curve norm, the actual integral Picard operator, the fixed-point equation by the fundamental theorem of calculus, zero vertical derivative at time zero, a local smooth extension and full-interval continuation. It uses the already proved Banach implicit-function interface. I.4.17–I.4.19 are consequently `proved`, with no additional regularity premise. See [the proof chain and API migration](LEE_D5_PROGRESS.md).

## Smooth-function spaces and Fréchet constructions

The exact multiindex/ordered-partial correspondence in I.6.41 and I.6.44 is proved. Countable locally convex final limits of complete embedded stages are complete, and bounded sets lie in one stage and are bounded there. These hypotheses are verified for the actual test-function LF space. I.6.46–55 now include open mapping, the Fréchet closed-range theorem, distributional differentiation, the full Heaviside exercise, strong-dual cohomology and finite-codimension closedness. I.6.57(i), covering spaces, circle winding/power maps, the torus, and basic singular homology extend the implementation into I §7. The strict LF theorems use inherited stage topologies and the explicit locally convex final property. An independent construction identifying arbitrary abstract successive-stage topologies with those inherited topologies remains outside the present interface; the actual test-function case is proved. No new input is introduced.

## Dual cohomology and algebraic topology

I.6.52 uses actual kernel/image quotients, including non-Hausdorff quotients. Its strong continuity takes the precise bounded-lifting condition on the Hausdorff quotient in the source; the finite-dimensional and zero-boundary cases are proved. Fréchet/LF openness is supplied internally by the direct wrappers. I.6.56 now proves the controlled correction series in the actual locally convex topology, derives finite-dimensional cokernel and closed range, and supplies I.6.57(ii) for the actual original diagram. Completeness of the cycle spaces and compactness of the restricted map are derived internally. No Schwartz/cohomology finiteness premise is accepted.

I §7 uses actual coverings, path homotopy classes, singular chains and homology. The opposite-group convention is justified by representative formulas. General genus surface presentations, the noncommutative wedge example and the recorded chain-level gaps remain explicit.

## The matrix proofs

`GraphMatrices.PositivePrincipalProperty` is a reusable proposition separating the diagonal-shift argument from the spectral argument. It is **proved** by `GraphMatrices.perronFrobenius_proved` in `GraphSpectral.lean`. All numbered entry points discharge it internally.

The proof chooses a maximum of the quadratic form on the unit sphere, replaces coordinates by their absolute values, invokes mathlib's variational eigenvector theorem, and proves strict positivity by a finite graph maximum principle. Subtracting a minimum coordinate ratio proves one-dimensionality of the eigenspace. The symmetric spectral theorem turns this into algebraic multiplicity one.

For integer witnesses, strict inequalities survive rational approximation and clearing denominators. In the zero case, an invertible rank-one diagonal perturbation and its adjugate produce a nonzero integer kernel vector; simplicity fixes its sign. These arguments have no unproved Perron–Frobenius assumption.

## Functional analysis I.6.9–16

No new external input is used. In particular, the closed range theorem cited as [Ru2, 4.14] in I.6.11 is derived from mathlib's open mapping theorem, Hahn–Banach extension/separation, and a proved geometric-series correction lemma. I.6.12 is derived from Arzela–Ascoli and the isometric bidual embedding. All clauses of Mini-Exercises I.6.10 and I.6.16 are proved. The latter's existence example is a closed diagonal operator on actual complex `l2`, a different valid example from the Appendix derivative operator.

## Functional analysis I.6.17–28

No new external input is used. I.6.18 proves the double-adjoint equality as equality of `LinearPMap`s, including the domains, from graph orthogonality. Its second range identity retains the source's closure. I.6.19 proves that both actual ranges are closed from the stated coercive estimate and obtains unique orthogonal components. Mini-Exercise I.6.20 constructs the range functional and obtains actual preimages using Hahn–Banach and Riesz representation; neither closed range nor the desired decomposition is assumed.

I.6.21 uses the source's countable-generation hypothesis **modulo null sets**. It constructs a generated sub-sigma-algebra and a finite-measure cover, invokes mathlib's countably generated Lp separability result there, and transports a countable measure-dense family back to the original measure. The original sigma-algebra is not assumed literally countably generated. I.6.23 records a countable orthonormal family with dense linear span, not an algebraic Hamel basis. I.6.25 retains a nonempty finite family and a strictly positive bound; the nonempty defining family convention is explicit.

Mini-Exercise I.6.27 uses actual mathlib `Lp` equivalence classes for the restricted Lebesgue measure on [0,1]. For 0 < p < 1 the explicit `ANNS.Lp.metric` has distance equal to the p-th power of the usual quasi-norm. It is deliberately passed as the metric in the continuous-dual statement. No triangle inequality or normed-space structure is asserted for that quasi-norm. The half-interval counterexample and the Appendix's mass-halving/iteration proof of the zero continuous dual are proved internally, including continuity of the cumulative integral and the intermediate-value construction of the split. I.6.28 proves equality iff almost-everywhere equality.

## Functional analysis I.6.29–40

No new input is used. I.6.35 (Mackey's theorem, cited as [V, Theorem 6.1]) is proved using a separate seminormed copy for each continuous seminorm, its complete dual, the isometric bidual embedding and Banach–Steinhaus. Completeness of the original space is not assumed. Even Hausdorffness is unnecessary for this boundedness identity.

The strong topology in I.6.37 uses all nonempty sets bounded for the **opposite weak topology**. The supremum seminorms are proved finite using I.6.36. For a locally convex source, Mackey identifies these sets with the original bounded sets used by mathlib `StrongDual`; both identity maps are proved continuous. I.6.38 therefore compares the actual strong and operator-norm topologies. I.6.39 uses continuous precomposition transported through that proved equivalence. No topology equality or boundedness conclusion is taken as a premise.

## Future external inputs

The intended policy is to allow a precisely identified result that ANNS explicitly treats as an accepted input, while keeping its use visible and removable.

1. Record the ANNS location, the exact cited statement and edition, the formal type, and the reason the input is needed.
2. First look for a theorem or a suitable combination of theorems in the pinned mathlib.
3. Express a remaining input as a named proposition or structure, passed as an explicit parameter to dependent results. Avoid implicit global instances that conceal it.
4. Mark dependent catalog entries `conditional` only after extending the catalog schema and displaying the input list. The historical full-flow entries followed this policy until their premise was discharged in v0.10.0.
5. Do not count `P → P`, or a restatement of the entire desired conclusion as an input, as a formalization of that conclusion. An input should isolate an independently meaningful prerequisite and permit actual downstream reasoning.
6. When an input is proved, replace the parameterized entry point by a theorem that supplies the proof and update the registry and audit.

A citation in the bibliography is evidence about provenance, not by itself authorization to admit the cited result. Automatically extracted citation mentions are not logical dependencies.

## Siegel’s majorant theorem

All seven entries in II §1 are available via `import ANNS.ChapterII.Siegel`. Search for `Siegel` or `優収束` to find [II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225). Under the [small-divisor and positivity hypotheses](SIEGEL.md), `theorem_II_1_1` proves convergence of a given normalized formal solution of (59). The companion `theorem_II_1_1_exists` also proves existence and uniqueness. No external theorem is required as an input.

## The v0.13.0 topology and differential-geometry additions

No new accepted mathematical input is introduced. The projective quotient, its topology and characteristic maps form an actual mathlib CW complex. The triangle chain complex is explicitly compared with singular simplices, but no general simplicial/singular comparison is assumed. Integral universal coefficients and Čech–singular comparison remain unfinished; complex-coefficient duality uses proved Baer injectivity and actual categorical homology.

Flat Cousin data construct an actual total-space quotient and discrete-fiber covering. The monodromy theorem uses unique path lifting and proved transition products. The converse classification remains partial. The separately implemented circle suspension is the literal integer quotient; its topological triviality does not settle its flat classification.

I.8.2 constructs and glues manifold flows using the proved I.4.19; it assumes no flow-existence oracle. I.8.10 starts with ordinary smooth chart systems and mfderiv f p=0, then proves the coordinate first-derivative condition, Hessian chain rule and invertible-Jacobian congruence. The torus index computation uses mathlib's maximal dimension of a negative definite subspace and its proved Sylvester inertia theorem.

The remaining tubular, Ehresmann and Whitney entries are explicitly partial. The flow-trivialization lemma takes an actual horizontal vector field and flow; construction of that vector field is not claimed. The vector-valued relative approximation theorem takes local smooth extendability on the closed set, proves the global extension by a partition of unity, and constructs the approximation and relative homotopy. Deriving that extendability from the general intrinsic submanifold hypotheses is still required. These ordinary hypotheses are exposed in auxiliary lemmas and are not registered as accepted versions of the missing theorems.

Exercise I.7 uses the actual ring of functions on U, not a ring retaining arbitrary values outside U. Membership is equivalent to having an analytic total extension on a neighborhood of each point of U. For proper U, a nearest point of its closed complement supplies a disk inside U and an explicit pole function mapping an interior sequence to N. Entire sinc cardinal functions then separate those evaluations. The finite-support ideal argument proves non-finite-generation. No Riemann mapping theorem is assumed; neither connectedness nor simple connectedness is needed. The explicit entire-function ideal uses the Appendix's finite integer support condition.


I.8.13 extends a given continuous homotopy and smooths it while fixing the two endpoint slices. Its retraction reduction is an explicitly scoped auxiliary theorem. Open-target projections and the radial retraction onto spheres are constructed internally; the circle example uses those proofs. For I.8.14, the actual scalar smooth-function restrictions, overlap conditions, unique gluing and continuous linear cover equivalence are proved. No general smooth bundle trivialization/transition theorem is inferred from that Euclidean scalar case.

## The v0.14.0 section-space additions

I.8.14 is now proved for genuine smooth complex vector bundles using ordinary chart/trivialization/compact-cover data. Actual gluing, its inverse, closedness, completeness and both directions of the coordinate-change continuity are proved. I.8.16 constructs the actual locally convex final topology and proves the stage embeddings, complex scalar continuity and strict LF conclusions. I.8.18 proves the measure integral's continuity from a uniform estimate; neither an integral-continuity input nor the incomplete I.8.17 estimate is assumed.

At the v0.14.0 snapshot, I.8.15 and I.8.17 were partial (both are completed in v0.16.0 below). Local norm-comparison implications do not assert existence of the required Hermitian estimates, and countable coordinate seminorms do not replace formula (28)'s finite compact pieces. The registry remains empty. The [source correspondence review](SECTION_SPACES_REVIEW.md) spells out these boundaries.

## The v0.15.0 local-space and density-current additions

The Hermitian local comparison constants, inverse-Jacobian density formula, local Lp coordinate invariance, countable quotient gluing and actual bundle-fiber representative gluing are proved. Finite compact pieces are constructed by shrinking a finite cover of the compact Hausdorff support. At v0.15.0 formula (28) was a proved continuous separating family; its topology equivalence was completed in v0.16.0 below. The scalar density current uses its actual integral and an L1 estimate; smooth tests prove the kernel is exactly a.e. equality.

Overlap compatibility, membership in a smooth atlas, a positive-definite continuous metric, and local integrability are ordinary data/hypotheses of the statements, not accepted external conclusions. There is no input asserting gluing, norm comparison, measure transformation, current continuity or current injectivity. At v0.15.0 the full bundle-quotient/cover adapter and the general oriented exterior-form integral were explicit gaps; v0.16.0 completes the former and proves the local form-integral components below. See [the current source review](SECTION_SPACES_REVIEW.md).

## The v0.16.0 quotient, derivative and form-integral additions

The bundle quotient/overlap-kernel equivalence, canonical cover changes and their local Lp restrictions are proved from actual smooth transitions and Jacobians. Higher-derivative constants are proved by chain rule, Leibniz estimates and compactness; no transition bound or finite-piece topology equivalence is assumed. The Hermitian model is generalized to a normed complex space so that the standard bundle coordinate model is included at all ranks.

The exterior pairing is the actual tensor contraction of the shuffle-normalized exterior product. Coordinate integration is a Bochner integral of the actual top-form coefficient. Its determinant rule, positive-Jacobian invariance and orientation sign are proved. Local form-current continuity, the order-zero estimate, a.e. quotient descent, compact parametrized integrals and Euclidean simplex currents require no accepted integral or current theorem. Positivity of the Jacobian is the ordinary orientation hypothesis; smooth maps, compact domains and locally integrable coefficients are ordinary data.

At v0.16.0, global tangent/exterior-bundle integration, general-degree current injectivity, general manifold simplex currents and submanifold currents were unimplemented, not accepted inputs. The v0.17.0 additions below resolve local injectivity and the coordinate integration layer. Scalar-density injectivity from v0.15.0 remains proved. Exercises I.5 and I.6 retain their Appendix-derived prerequisites. The active external-input registry remains empty.

## The v0.17.0 separation, atlas integral and smooth simplex additions

The exterior-pairing separation theorem is proved by actual complementary determinant forms and Hahn–Banach. The local current kernel is proved using mathlib's vector-valued fundamental lemma, with completeness of the coefficient space explicitly required. No current injectivity theorem is accepted.

Finite compact smooth partitions are constructed from ordinary open-cover data. The global integral is a finite sum of actual Bochner coordinate integrals. Independence of the partition, support bound and oriented cover is proved by overlap localization, the Jacobian theorem and finite double sums. Local L1 regularity supplies all weighted integrability requirements. Derivative/frame compatibility of form families is ordinary coordinate data; no integral-invariance or gluing conclusion is a structure field.

The near-simplex integral uses an actual derivative on an open neighborhood of a compact set, and is continuous for the compact-open topology of continuous forms. All smooth forms carry the topology of actual jets; values, jets, vector operations and separation are verified. The resulting all-smooth-form continuous functional and finite-chain extension introduce no boundedness premise on the form. Swapping frame vectors changes the sign; an actual orientation-reversing reparametrization is still pending.

Global tangent/exterior-bundle LF continuity and injectivity, general manifold simplex targets and I.8.21 are explicit gaps. The active external-input registry remains empty; existing Appendix dependencies and earlier gaps are retained.

## The v0.18.0 actual-bundle and reparametrization additions

Actual inverse tangent maps obey the chart chain rule. Their bundle-valued alternating forms are paired with actual dual-fiber forms; trivializations cancel and the determinant law follows. The resulting integral requires only the stated coordinate L1/continuity/support hypotheses and ordinary oriented covers.

Dual-density kernel compatibility is an explicit equality involving actual fiber transition maps and the actual Jacobian. It is coordinate data, not a continuity or integral-invariance theorem disguised as an input. Local L1 coefficients give scalar integrability, and an explicit compact supremum/L1 estimate proves continuity. The genuine bundle LF topology, finite smooth partitions and support comparison prove the global current and its cover/exhaustion independence. The final identification for the dual alternating-form bundle and global quotient injectivity remain gaps, not accepted inputs.

A reparametrization contains only a smooth open partial homeomorphism, containment of the simplex in its source and equality of its image with the simplex. The derivative chain rule and Jacobian theorem prove the current sign. Positive/negative determinant is the ordinary orientation hypothesis. The concrete interval reversal supplies and proves those data. This resolves the reparametrization gap recorded for v0.17.0 above; manifold targets remain.

The preserved [Round84 external project](EXTERNAL_PROJECTS.md) retains A03 Cartan B and A04 compact-curve triangulation in its own recorded endpoints. Neither is imported into this ANNS library. The active mathematical-input registry remains empty.

## The v0.19.0 localization, quotient and model-change additions

The earlier v0.18.0 localization/global-injectivity gap is discharged for arbitrary compatible locally L1 dual-density kernels. Compact smooth tests are actual bundle sections constructed by inverse trivialization and zero extension. Their global current equals their ordinary chart integral by the proved partition machinery. The vector-valued fundamental lemma gives a.e. zero of the entire continuous linear functional; no uncountable intersection of a.e. sets is used. The quotient's null submodule is defined by coordinate a.e. vanishing, not by zero current, and its linear injection is a theorem.

Complex finite dimensionality of real alternating forms follows from injective evaluation on real basis words. The model equivalence, total-space homeomorphism and transported vector/smooth bundle instances are constructed, and actual dependent fibers are kept. Ordinary local L1 regularity and actual transition equalities remain explicit hypotheses on coefficient data; neither injectivity nor LF continuity is assumed.

The concrete plane one-form example combines the finite form kernel, actual transported smooth bundle, localized LF tests, exterior-integral equality and current injectivity. The induced dual alternating tangent-form bundle on a general manifold and its identification with the earlier coordinate wedge integral remain unimplemented, not accepted inputs. These are the remaining I.8.19 boundaries; the generic finite-model and global dual-density separation steps are now proved. The active mathematical-input registry remains empty.

## The v0.20.0 general-manifold and path-Stokes additions

I.8.19–21 now use the actual induced dual alternating tangent-form bundle. Complex linearity, real smoothness, countable adapted covers, the coordinate identities and the exterior kernel's transition law are proved. The finite form model changes only the model, preserving the original dependent fibers. The actual a.e. quotient has its null submodule defined independently of the current, and its injection and LF continuity are theorems.

Compact pullback continuity follows from genuine bundle evaluation and the proved Fréchet closed graph theorem. Smooth simplices act on all smooth forms with no global boundedness restriction. Proper-map currents use actual compact preimages and the proved finite-partition integration; none of their continuity, support or coordinate-invariance conclusions is assumed. A proper embedded submanifold is the inclusion-map specialization. These proofs discharge the I.8.19–21 implementation gaps recorded in the historical sections above; they do not add or remove a registered accepted input.

For I.8.22's one-dimensional integral, the smooth one-form is supplied with an explicit pointwise equality to the actual manifold differential of a smooth scalar function. This describes exactness; the integral/endpoints equality is then proved by measure preservation, the manifold chain rule and the fundamental theorem of calculus. The general differential/connection operators, their transposes and higher-dimensional Stokes remain unimplemented. No blanket Stokes assumption is registered. Exercise I.5's later current/duality/Lelong–Poincaré prerequisites and Exercise I.6's sphere/Laurent prerequisites remain.

## The v0.21.0 exterior derivative, dual matrix and box-Stokes additions

Scalar exterior differentiation is built on actual manifold tangent forms and the existing smooth section model. Chart independence follows from mathlib's actual exterior pullback formula and chart derivatives. First-jet evaluation and the proved Fréchet closed graph theorem give continuity. Vanishing on an open complement proves preservation of closed support bounds, and the constructed LF universal property gives test-space continuity. Signed strong-dual transpose continuity and square-zero are proved. No differential operator or continuity property is supplied as an accepted input.

On a trivial coefficient bundle a smooth endomorphism-valued one-form is ordinary connection data. Its alternating action is a bounded complex bilinear map. The negative transpose gives the actual dual matrix, and degree-zero pairing Leibniz follows from differentiation of evaluation. The operator on coefficient-valued currents transposes this dual test connection. The general nontrivial-bundle connection, full exterior paired Leibniz/formal-adjoint theorem and regular-current compatibility remain unproved; none is hidden in a structure field or registered as an input.

Box Stokes uses mathlib's Bochner divergence theorem, with integrability proved from smoothness near the compact box. Each face current is the existing actual parametrized integration current with a proved affine derivative and the explicit orientation sign. The current equality is proved in the strong dual. The box result does not imply or claim the full arbitrary-simplex or submanifold-with-boundary statements. This supersedes the earlier scalar-differential and box-Stokes gaps while retaining the general Stokes boundary. The active external-input registry remains empty and no additional exercise is counted complete.

## The v0.22.0 general bundle and simplex additions

This increment supersedes the previous nontrivial-bundle frame-compatibility gap. A `PrimalAtlas` supplies ordinary smooth local connection one-forms satisfying the usual matrix gauge law. Actual primal and dual frame changes come from the bundle trivializations. Operator overlap and continuity are proved; they are not structure fields. Differentiating the actual inverse identity proves the negative-transpose dual gauge law. The induced dual-valued exterior connection is an actual smooth section and is continuous in the already constructed Fréchet and LF topologies. Signed strong-dual transposes act on ordinary and compact currents. No square-zero result is claimed for an arbitrary curved connection, and neither connection existence from arbitrary bundle data nor comparison of distinct connection atlases is asserted.

Simplex coordinate splitting is measure preserving. Fubini and one-dimensional FTC prove the coordinate-flux integral of the actual exterior derivative, with integrability derived from neighborhood smoothness. The actual derivative defines the smooth pullback to arbitrary Euclidean-target simplex maps. The several upper endpoint fluxes still need geometric identification with the single oriented slanted face. General manifold-target and submanifold-with-boundary Stokes remain unproved; no such statement is an input.

The coordinate covariant integration-by-parts theorem uses the explicitly constructed negative-transpose dual matrix and the actual derivative of evaluation. Vanishing of its boundary term is expressed as equality of the two endpoint pairings, an ordinary boundary condition. The full arbitrary-degree exterior formal-adjoint theorem and the regular-current compatibility theorem remain separate. The active external-input registry remains empty. No additional exercise is counted complete.

## The v0.23.0 oriented simplex and local boundary additions

The former slanted-face and manifold-target simplex gaps are discharged. Affine vertex reflection is proved involutive, simplex-preserving and of absolute determinant one; change of variables and an affine alternating cofactor identity give the actual face signs. Manifold pullback uses actual `mfderiv`, with smoothness and commutation with d proved in local charts. No Stokes identity is an input. Finite face chains give the actual boundary currents, which are closed by d²=0; combinatorial square-zero of the chain boundary is not separately claimed.

Both form degrees in the exterior pairing are now arbitrary in the covariant coefficient Leibniz and coordinate integration-by-parts identities. The boundary condition in the zero-boundary version is an ordinary pointwise equality of paired boundary values. The full exterior formal adjoint still requires alternating/regrouping these coefficients and a global integration theorem; it is not hidden in a field or premise.

Compact support gives an enclosing box for the full-space and half-space Stokes proofs. The actual exterior derivative is local, so artificial box faces vanish. The remaining half-space face has the outward orientation sign. Manifold-target versions require ordinary smoothness and compact support of the actual pulled-back form. They do not assume a boundary atlas or a triangulation; general submanifold-with-boundary Stokes remains to be assembled. The active mathematical-input registry remains empty. No additional exercise is counted complete.

## v0.24.0: actual chain homology and conditional analytic implications

The active external-input ledger is still empty. The actual face-chain boundary now squares to zero by proved barycentric face identities and signed double-sum cancellation. Periods descend to actual homology and de Rham quotients, including degree zero. Comparison with ordinary singular homology is not assumed or claimed.

The elliptic modules prove general implications from ordinary hypotheses on actual spaces and maps: a compact inclusion, the explicitly written a priori estimate, dense domain, and equality with the actual adjoint. `RegularOperatorSubspace` additionally exposes its regularity premise. These are not evidence for the geometric Sobolev estimates or elliptic regularity, which remain unimplemented; I.8.31–35 remain partial. The [historical review of the hypotheses](I8_ANALYTIC_PROGRESS.md#explicit-hypotheses-and-sources-still-requiring-work) lists the relevant ANNS, [Kod] and [Dy] references.

The angular-form and L2 counterexamples require no accepted input. The Hilbert energy identity checks every composition-domain condition, but its geometric Hodge adapter remains. The full exterior formal adjoint and global boundary-atlas Stokes are still unfinished. None of these gaps is hidden behind a structure containing the desired conclusion. The I.8.48 basis claim and other dependent exercises remain explicitly partial or unstarted.

## v0.25.0: general formal adjoints and Sobolev completion

The full exterior Leibniz identity uses the actual shuffle product, proved block permutations and exact factorial cancellation. Global Stokes on an oriented boundaryless manifold constructs its compact partition and smooth zero extensions. The general primal bundle derivative is glued from actual smooth connection matrices satisfying the ordinary gauge law; the negative-transpose dual is constructed. The integrated formal-adjoint formula and its compatibility with the actual regular-current embedding are proved. Only the dual test form requires compact support. A curved connection is not assumed flat. No Stokes, integration-by-parts, gluing or continuity conclusion is an input.

Boundary Stokes is proved for local half-space parametrizations smooth on an ambient open neighborhood of the relative compact support. Global boundary-atlas assembly and the general submanifold-with-boundary current remain. Connection existence from arbitrary bundle data and connection-atlas comparison also remain. Scalar current multiplication is continuous on the actual LF/strong-dual spaces; positive-degree wedge and proper current pushforward are still separate.

The Sobolev space for fixed ordinary choices is an actual Hilbert completion of an injective L2 jet map on genuine smooth bundle sections. Nonnegative square partitions are constructed, all canonical partials are proved L2, and the exact coordinate-domain squared norm is proved. The image is linearly bijective with the original smooth sections. Completeness, nondegeneracy and the dense inclusion are conclusions. The first-linear inner product convention is explicit. No identification of this Sobolev topology with the stronger smooth Frechet topology is claimed.

Equivalence of different Sobolev choices, the order-zero locally-L2 identification, Rellich/Sobolev embedding and the geometric elliptic estimates/regularity remain unproved. Earlier abstract analytic implication theorems still require their documented hypotheses; the new completion alone does not discharge them. The active external-input ledger remains empty, and no new whole exercise is counted complete.

## v0.26.0: current operations and sheaf cohomology

Smooth scalar wedge is the actual shuffle product on tangent forms. Fréchet continuity follows from the proved closed-graph theorem and actual point evaluations; stagewise support control gives LF continuity. Proper pullback uses compact preimages and the LF universal property, and its strong-dual transpose is defined on arbitrary scalar currents. The native chain rule proves composition. Exterior naturality gives the dimension-dependent current sign; the natural-number degree corollary explicitly assumes the test dimension fits both ambient dimensions. No negative-degree total complex is claimed. The actual proper integration current from an oriented boundaryless source is closed by the previously proved global compact-support Stokes theorem. General boundary-atlas assembly and coefficient-bundle current extensions remain.

Chapter II uses the existing pinned mathlib to prove categorical structure and enough injectives for sheaves of modules on arbitrary topological spaces. Cohomology is the actual right-derived section functor; injective resolutions exist by these proved instances. H0/sections comparison and positive-degree vanishing on injectives are conclusions. Stalkwise assertions, long exact sequences, flabby/soft/fine acyclicity and their concrete analytic applications remain separate. The complete finite-tuple shrinking lemma II.3.114 extends the Appendix-based I.3.10 proof; its full closure containment is proved, not replaced by trace containment.

External Stacks files were inspected at a fixed commit and not imported, copied into the mathematical source or independently compiled. Their announced coverage is not counted as ANNS coverage. The [reuse report](CHAPTER_II_REUSE.md) records stronger hypotheses, API differences and unverified candidates. No new mathematical input was added; the active ledger remains empty.

## v0.27.0: boundary regions and stalkwise exactness

Boundary-domain charts supply only the geometric membership description of a region as empty, full or a closed coordinate half-space. A compact smooth partition is constructed. Stokes, outward boundary orientation, independence of partition/support/cover and the frontier correspondence are proved. Restricted measures give continuous region currents; their transpose under the actual LF exterior derivative is proved equal to independently defined face integrals. Properness is required of the ambient smooth map. No realization/doubling or proper-extension theorem for arbitrary abstract boundary manifolds is silently assumed.

The actual module stalk functor is linear over the stalk ring, exact and colimit-preserving. Kernel/image/cokernel comparisons and stalkwise criteria use the fixed mathlib and selected proof adaptations from two pinned Stacks files. These proofs were compiled in ANNS; the complete external package is not a dependency and has not been independently built. Code reuse is not an external mathematical input. Flabby-kernel exactness on sections and closure under quotients are proved; derived acyclicity, soft/fine theory and the right-derived/derived-category bridge remain. The [source record](CHAPTER_II_REUSE_SOURCES.json) and [license notice](THIRD_PARTY_NOTICES.md) identify the copied portions. The active mathematical-input ledger remains empty.

## v0.28.0: Sobolev weak jets and closed operators

For the constructed fixed-choice Sobolev Hilbert space, the completed jet map is an isometry onto the closure of the actual smooth L2 jets. Mathlib's Schwartz integration-by-parts and injective continuous L2-to-tempered-distribution map prove the weak-derivative identities, then injectivity of every lower-order map. Their dense range, contraction, identity and composition laws are proved. The full jet operator has its actual domain in the order-zero completion; its graph is closed and is the closure of the smooth graph. No elliptic estimate, weak-derivative identity or completed-map injectivity is an input.

The separate Euclidean `weakDerivative` uses the maximal L2 distributional domain. This is not a claim that all weak jet families satisfying only those equations are globally compatible bundle jets. No boundary condition or geometric Hodge domain is hidden in that operator. The distribution space used for the proof has mathlib's pointwise topology; no new identification with the strong dual topology is asserted. The order-zero Sobolev target remains the actual constructed Hilbert completion; identification with the full locally-L2 bundle quotient and choice independence remain to be proved.

## Smooth triangulation status

This historical note describes Chapter I. For the separate construction in formulas (202) and (203) see [smooth oriented triangulations](#smooth-oriented-triangulation).

ANNS v1.2, Chapter I §8.4, printed p.124 / PDF p.142, cites **[Mu1, Theorem 10.6]**. The local revised-edition scan of J. R. Munkres, *Elementary Differential Topology* was visually checked at printed pp.103–105 / PDF pp.108–110. The theorem gives smooth triangulations; it also states a boundary-extension version. The full local-source hash and exact provenance are in [the registry](external-inputs.json). The existence theorem is not proved in this library, and no general theorem for it was located in the pinned mathlib searches. Round84's separate A04 for compact complex curves has not been imported and is not a substitute for the general smooth-manifold result.

The user explicitly authorized accepting smooth triangulability on 2026-12-08. This authorization is retained under `authorized_pending_inputs`, with status `authorized-not-instantiated`. The prepared contract [Triangulable](../ANNS/ChapterI/TriangulatedGoodCover.lean) says only that a locally finite simplicial realization and a homeomorphism exist. Its ordinary geometric data include no good-cover, Stokes, cohomology or duality conclusion. Open stars, their actual finite-intersection homeomorphisms and contractibility, finite intersection with compact sets, and finite vertices/faces for a compact space are proved from those data. `goodCover_of_triangulable` keeps the existence parameter explicit.

**No general smooth manifold has yet been assigned an instance of that contract.** This smooth triangulation input remains outside the active list. When the existence theorem is used for a numbered result, move this entry into the active list and mark every dependent catalog row conditional. For smooth singular chains, the topological payload alone is insufficient: smooth face compatibility must also be supplied in the exact required form. Čech/singular comparison, smooth/continuous chain comparison, de Rham comparison, Poincaré duality and boundary-manifold realization are not part of this accepted existence statement. Compactness-to-finiteness is already proved and need not be admitted separately.

## v0.29.0: Sobolev choice independence and local L2

Remark I.8.23 is now proved. Compact inverse-Jacobian measure domination, the actual matrix transition formula and chain/product rules give uniform same-order L2 bounds. Summing finite overlaps proves equivalence of the genuine Sobolev norms under arbitrary cover, trivialization and square-partition changes. The identity on actual smooth sections extends to a continuous complex-linear equivalence of completions, with inverse, composition and compatibility with lowering order. No Jacobian estimate, Sobolev comparison or completion equivalence is an accepted mathematical input.

The actual existing locally-L2 measurable-section quotient, not a renamed completion, now has an injective finite localized-L2 map. Its norm separates classes; triangle and scalar laws are proved. Actual smooth sections map injectively into this quotient with exactly their order-zero Sobolev norm. This does not establish completeness or smooth density of the whole quotient, nor its surjective identification with the order-zero completion. Those assertions belong to the unnumbered paragraph following the remark and remain separate from the completed numbered statement. The arbitrary Riemannian/Hermitian metric comparison, Rellich, Sobolev embeddings and geometric elliptic estimates/regularity also remain.

Ordinary data are the smooth vector bundle, smooth coordinate covers and finite subordinate smooth square partitions. Such partitions are already constructed for compact manifolds. The active external-input list and the authorized-but-uninstantiated triangulation entry are unchanged. The [current review](I8_ANALYTIC_PROGRESS.md) and [consumer example](../Examples/SobolevChoices.lean) distinguish the completed claim from its subsequent prerequisites.

## v0.30.0: Actual local L2 completion and circle Fourier analysis

The actual locally-L2 measurable-section quotient is complete and smooth sections are dense. The proof constructs weighted inverse-trivialization lifts, proves their a.e. well-definedness, and bounds each compact chart-overlap kernel by the genuine inverse-Jacobian and matrix estimates. Localization followed by reconstruction gives a continuous idempotent; its fixed set is exactly the localization range. Closedness supplies completeness. Mathlib's compact smooth Lp approximation supplies density after finite-product approximation and bounded reconstruction. The exact smooth norm equality therefore extends to a surjective linear isometry from the order-zero Sobolev completion. None of reconstruction, closed range, completeness, density, or this identification is an accepted premise.

The Fourier model for I.8.25 uses normalized l2 coordinates with the exact squared weight `sum_{m=0}^k |n|^(2m)`. A nonzero diagonal multiplier injects it into the actual probability-Haar L2 space of `AddCircle (2*pi)`. Membership, ANNS normalization, smooth-periodic derivative formulas and Parseval norm identities are proved. Finite-rank operator-norm approximation proves compactness of strict lower-order maps. The integer p-series and Holder map prove absolute convergence of subcritical Fourier derivatives; sup-norm synthesis and termwise differentiation prove actual C^l representatives and bounds. The continuous representative is verified to give the same L2 class.

This Fourier `Space k` has not yet been identified with the existing atlas-based `CoordinateCover.SobolevSpace P k`. The chart/periodic norm comparison and smooth-periodic completion identification remain. Arbitrary metric comparison and general-manifold geometric estimates remain separate. No whole new exercise is counted complete. The active input registry stays empty; the triangulation existence entry remains authorized but uninstantiated, with no new consumers. See [current scope](I8_ANALYTIC_PROGRESS.md) and the [local-L2](../Examples/LocalL2Completion.lean) / [circle](../Examples/CircleSobolevAnalysis.lean) examples.

## v0.31.0: Intrinsic symbols, circle elliptic analysis and native periods

No accepted mathematical input is added. The circle is the actual quotient AddCircle (2*pi), with its constructed smooth atlas and a proved diffeomorphism to the native unit circle. The existing chart Sobolev completion is now canonically equivalent to the Fourier model, for any cover and square partition, preserving smooth sections and order maps. This discharges the v0.30.0 model-identification gap.

General smooth differential operators use their actual local multiindex formula. Exact oscillatory-jet polynomials, compact phase/fiber realizations and polynomial coefficient uniqueness prove symbol independence and native-bundle smoothness. The forward W^(k+m) to W^k bound, smooth/LF continuity and support preservation are proved from coefficients and compact chart overlaps. An ordinary reverse elliptic-estimate premise remains explicit in the general realization theorem; it is fully discharged for every positive-order scalar circle elliptic operator. The one-order gain and all-order Fourier criterion prove regularity on its Sobolev domain. The maximal weak-L2 starting case and self-adjoint domain equality are not claimed.

Actual positive Hermitian forms and positive continuous chart densities yield proved norm comparisons and completed equivalences. Riemannian tangent fibers use the metric-induced norm with the original topology. Their inverse-chart Gram densities and the actual derivative/Jacobian transformation are now proved. A canonical global Riemannian measure, and its equality with the chart integrals, remain separate constructions. Positivity or continuity of ordinary geometric data is not an elliptic theorem accepted as a premise.

For Appendix I.8.48 the native circle form complex is identified with actual smooth periodic coefficients. The mean-zero primitive is constructed using the proved Fourier inverse and regularity. Its quotient is the existing native ker(d)/im(d), with a continuous linear period equivalence to C; the period equals the independently constructed simplex current. H^0 has dimension one and higher circle groups vanish. No general de Rham theorem, homotopy invariance or Hodge theorem is an input. The radial homotopy transfer to the punctured plane remains, so the whole exercise is still partial.

All earlier source and exercise boundaries remain unless explicitly discharged in [the current I.8 review](I8_ANALYTIC_PROGRESS.md). Smooth triangulation existence remains authorized but uninstantiated; the registry still has zero active inputs and one pending entry.

## v0.32.0: weak circle domains and native smooth interfaces

No external mathematical input is added. [CircleWeakDerivatives](../ANNS/ChapterI/CircleWeakDerivatives.lean) starts from the actual L2 pairing against all actual smooth circle functions. Fourier coefficients prove equivalence with the Sobolev graph and smoothness of weak D^m solutions with smooth right-hand side. [CircleDerivativeAdjoint](../ANNS/ChapterI/CircleDerivativeAdjoint.lean) proves the full adjoint graph, equality of domains, and even-order self-adjointness. Positive-order [Green operators](../ANNS/ChapterI/CircleDerivativeGreen.lean) are compact and invert the mean-zero component. These are proved special cases, not assumed general elliptic inputs.

[SobolevFrechetInclusion](../ANNS/ChapterI/SobolevFrechetInclusion.lean) proves the actual general smooth Fréchet inclusion is continuous, injective and dense at every Sobolev order. [SmoothEllipticRange](../ANNS/ChapterI/SmoothEllipticRange.lean) explicitly defines the smooth regularity premise on actual spaces. [SmoothEllipticDecomposition](../ANNS/ChapterI/SmoothEllipticDecomposition.lean) proves native smooth finite kernels and orthogonal decompositions conditional on that premise, compact inclusion, a reverse estimate and actual self-adjointness. This is a reusable implication, not a proof that arbitrary geometric elliptic operators satisfy those hypotheses. [CircleRegularityInstance](../ANNS/ChapterI/CircleRegularityInstance.lean) proves the regularity premise for actual circle D^m. The general analytic and geometric gaps remain in [the source review](I8_ANALYTIC_PROGRESS.md); no whole numbered general theorem or exercise is newly declared complete.

## v0.33.0: variable circle domains and actual L2 averaging

The active external-input registry remains empty. [Weak scalar regularity](../ANNS/ChapterI/CircleWeakScalarRegularity.lean) starts with actual smooth-test L2 pairings; the Sobolev domain and smooth representative are conclusions. [Actual adjoints](../ANNS/ChapterI/CircleScalarAdjoint.lean) use computed formal-adjoint coefficients and prove equality of full domains. Ordinary nowhere-zero leading coefficient and formal symmetry are hypotheses of a class of operators, not accepted analytic theorems. Formal symmetry is proved directly for [real positive divergence operators](../ANNS/ChapterI/CircleDivergenceSelfAdjoint.lean). [Native Green maps](../ANNS/ChapterI/CircleScalarNativeGreen.lean) are continuous in the original Frechet topology by a proved closed graph argument.

Generic [Green](../ANNS/ChapterI/EllipticGreen.lean) and [resolvent](../ANNS/ChapterI/EllipticResolvent.lean) results explicitly assume compact inclusion, an estimate and, where needed, density/self-adjointness; all are discharged in their scalar circle application. The [Garding estimate](../ANNS/ChapterI/CircleNativeGarding.lean) derives the intrinsic strong-symbol bound and actual native H1 bound from uniformly positive Re(a). General dimensions, bundles and higher order are still open and are not entered as accepted facts.

[Torus mollifier convergence](../ANNS/ChapterI/TorusMollifierConvergence.lean) uses actual product Haar measure, measure-preserving L2 translation, probability densities and Bochner integrals. Kernel continuity/compact support, nonnegativity, mass one and shrinking support are explicit data assumptions. Pointwise smooth-convolution and complex local-periodic d-bar compatibility are not asserted. [Circle graph averaging](../ANNS/ChapterI/CircleDerivativeAverages.lean) discharges translation invariance and closedness of the actual weak derivative graph. No whole Appendix exercise is declared complete by those partial results. Triangulation remains authorized and uninstantiated, with no new use.

## v0.34.0: Euclidean operators and actual convolution

The active external-input registry remains empty. [Reverse Laplacian regularity](../ANNS/ChapterI/LaplacianSobolev.lean) uses the actual Fourier/Bessel multiplier and mathlib Sobolev theory. [Maximal L2 graphs](../ANNS/ChapterI/DistributionRealizations.lean) use injectivity of the actual distribution embedding, and [Laplacian self-adjointness](../ANNS/ChapterI/EuclideanLaplacianSelfAdjoint.lean) includes the full H2 adjoint domain. The bounded Poisson inverse is proved from its existence, uniqueness and closed graph, not assumed. Euclidean constant coefficients and a complex Hilbert fiber are the stated setting; arbitrary bundle elliptic estimates are not accepted as inputs.

[Weak d-bar](../ANNS/ChapterI/WeakWirtinger.lean) assumes only the combined distribution derivative lies in L2. Its separate real weak derivatives are conclusions of [Sobolev gain](../ANNS/ChapterI/WirtingerSobolev.lean). [Actual pointwise convolution](../ANNS/ChapterI/PointwiseMollifiers.lean) is identified by Fubini with the Bochner L2 class for compactly supported L2 data. [Concrete kernels](../ANNS/ChapterI/ConcreteMollifiers.lean) prove every smoothness, support, nonnegativity and unit-integral requirement. [Energy](../ANNS/ChapterI/WirtingerMollifierEnergy.lean) concerns the same actual derivative and smooth convolution. Periodic descent, local restrictions and general bundle gluing remain unproved and unused, not silently treated as accepted facts. Triangulation is still authorized but uninstantiated. No whole Appendix exercise is newly declared complete.

The [cutoff interface](../ANNS/ChapterI/CutoffWirtingerRegularity.lean) also proves the product formula from the actual distribution definition. Its local derivative data are explicit equations saying that the cutoff-weighted d-bar distributions have specified L2 representatives. H1 regularity and agreement where the cutoff equals one are conclusions. Open-set restriction/extension of the original locally L2 data is still unproved, not an accepted input.

## v0.35.0: local regularity and periodic convolution

The active external-input registry remains empty. [Lemma I.8.39](../ANNS/ChapterI/LocalDbarContinuousData.lean) assumes the original local L2 data and actual compact-test weak d-bar equations. Compact intermediate neighborhoods and smooth cutoffs, zero-extension identities, H1 gain and the L2 weak derivative conclusion are proved. No cutoff, elliptic estimate, real component derivative or regularity conclusion is accepted as an extra input. The proof follows an alternative Fourier/Bessel localization route.

[VariableScalarLaplacian](../ANNS/ChapterI/VariableScalarLaplacian.lean) explicitly assumes bounded temperate coefficients a,c and a bounded temperate inverse b with a*b=1; these are stated properties of the operator, not an assumed estimate or domain equality. [VariableLaplacianEstimate](../ANNS/ChapterI/VariableLaplacianEstimate.lean) proves the actual H2 representative and its bound. [Phase coefficients](../ANNS/ChapterI/VariablePhaseLaplacian.lean) prove those coefficient hypotheses for exp(i*l(x)). The local bundle theorem assumes actual weak equations in a chosen trivialization and continuous connection matrices. It does not assert an unconstructed global weak connection or general elliptic estimate.

[GeneralPeriodicMollifiers](../ANNS/ChapterI/GeneralPeriodicMollifiers.lean) assumes the usual explicit kernel properties (smooth compact support, nonnegativity, unit mass and shrinking support). A concrete kernel sequence is separately constructed. The underlying data are actual torus Haar L2 classes; their covering lifts are locally L2, and all quotient-measure/convolution identities used are proved. Arbitrary a.e. periodic descent, geometric torus energy and the native quotient-manifold differential comparison remain unused gaps. No periodic function is incorrectly regarded as globally Euclidean L2. The whole Appendix exercise I.8.38 remains partial. Triangulation remains authorized and uninstantiated.

## v0.36.0: matrices, weak frame changes and torus energy

The active external-input registry remains empty. [TorusWirtingerEnergy](../ANNS/ChapterI/TorusWirtingerEnergy.lean) proves the factor-four formula from Haar invariance, actual quotient derivatives and dominated differentiation. No energy, integration-by-parts or Stokes identity is assumed. [TorusComplexDerivatives](../ANNS/ChapterI/TorusComplexDerivatives.lean) proves the actual complex d-bar and negative Euclidean Laplacian comparison. The native quotient-manifold, trivial-bundle metric and geometric-integral adapters remain unclaimed; I.8.38 as a whole remains partial.

[MatrixPrincipalLaplacian](../ANNS/ChapterI/MatrixPrincipalLaplacian.lean) assumes explicit bounded temperate coefficient matrices and a left inverse. Domain equality, closedness, the representative and H2 estimate are proved. [CoupledPhaseLaplacian](../ANNS/ChapterI/CoupledPhaseLaplacian.lean) discharges those coefficient conditions for a concrete coupled nonconstant matrix. This does not assume or prove the arbitrary-principal-symbol elliptic estimate.

[LocalWeakDbarProduct](../ANNS/ChapterI/LocalWeakDbarProduct.lean) proves the weak product rule from locally L2 data and smooth coefficients on the open domain, constructing compact Schwartz tests and checking integrability. [LocalConnectionGauge](../ANNS/ChapterI/LocalConnectionGauge.lean) constructs the transformed connection from A and a pointwise left inverse B, and proves its gauge law and local H1 conclusion. The actual [bundle-frame adapter](../ANNS/ChapterI/BundleWeakFrameChange.lean) supplies the old weak equation in common base coordinates. The weak change-of-base-chart theorem, intrinsic global weak realization, general bundle estimates and general adjoint domains are remaining work, not accepted inputs. See [the precise current scope](I8_MATRIX_TORUS_PROGRESS.md).

## v0.37.0: regularity and actual de Rham complexes

The active mathematical-input registry remains empty. Local d-bar regularity uses actual weak tests, cutoff identities, Fourier/Bessel estimates, all Sobolev orders and uniqueness of smooth a.e. representatives. Native flat-torus charts, tangent derivatives, metric, volume density, Haar comparison and energy are constructed. The arbitrary elliptic-principal-symbol theorem is still unproved and has not been accepted as a premise.

Flat cocycle triviality is proved by lifting to the actual discrete principal covering. Radial and cylinder homotopies use actual exterior derivatives and Bochner integrals; compact support of the corrected primitive is proved. Compact-support cohomology consists of actual LF test forms modulo actual boundaries. The punctured-plane period-zero primitive is constructed on the exponential covering and descended using local logarithms. The angular-class basis is a conclusion, not an input.

Both ordinary and compact-support Mayer–Vietoris sequences are constructed on open Euclidean domains. The ordinary sequence uses actual restrictions, gluing and a smooth partition of unity on the open union; the compact sequence uses actual zero extensions and compactly supported forms. Their short exactness and commutation with the actual differential are proved before applying mathlib's homology sequence. Both are exported on the concrete ker(d)/im(d) quotients and their products, including degree zero. General Poincare duality and compatibility of connecting maps with integration pairings are not claimed. The scalar Euclidean Hodge Laplacian uses proved determinant/wedge formulas and actual integration by parts. General Hodge theory remains open. See [the exact representations and limits](I8_REGULARITY_DERHAM_PROGRESS.md).

## v0.38.0: native manifold homotopies and current duality

The active mathematical-input registry remains empty. The native smooth homotopy is actual geometric data on an open neighborhood of the closed cylinder; its integral operator, smoothness, linearity, continuity and cochain identity are proved. A smooth contraction is explicit data in the general-manifold theorem. Constructing one from abstract topological contractibility on a general native manifold remains unproved and is not silently assumed. The previous Euclidean-open theorem already constructs its own contraction.

Locally constant native dual-frame transitions construct a compatible connection atlas and prove square-zero. Frechet duality derives closed range from next-cohomology Hausdorffness; finite-dimensional versions derive Hausdorffness internally. Both the current degree signs and zero test-form endpoint are explicit. The abstract Cousin flat-bundle/native connection identification and the uniform dimension-reindexed current complex remain outside the completed scope.

The transposed native homotopy treats compact currents, namely duals of all smooth forms. It is not the LF-current Poincare lemma I.8.52. Native compact cube cohomology uses a transported coordinate integral; comparison with the intrinsic oriented integral remains. See [the precise representations and limits](I8_NATIVE_DUALITY_PROGRESS.md).

## v0.39.0: actual LF-current cube computation

General complete-coefficient fixed-support spaces are proved complete. A uniform-support closed-graph criterion proves the actual cylinder operators LF-continuous. Their continuous transposes construct arbitrary-current primitives and the scalar top class on the recursively parenthesized cube. No LF duality or continuity assertion is accepted as an input. Global geometric degree reindexing, flat-bundle transport and intrinsic integration comparison remain explicit limitations. [Scope and APIs](I8_LF_CURRENTS_PROGRESS.md).

## v0.40.0: actual integration and comparison

The signed current complex now has integer geometric degrees and proved dimension cutoffs. Actual native cube diffeomorphisms construct full atlas charts and oriented integration data; the cohomology isomorphism is proved to be intrinsic integration. Actual closed smooth simplices have extension-independent integrals and actual integer/complex boundary complexes. Flat Cousin transition maps construct native vector bundles and parallel frames, so compact-current duality uses only the next-cohomology Hausdorffness required by the source. LF-current Mayer–Vietoris is proved on Euclidean opens without a continuous-dual exactness input. The Cech row/column primitives, degree-zero/one comparison and its refinement naturality are constructed. Constant-metric all-degree formal adjoints follow from actual Haar integration by parts and a proved positive definite integral pairing. None of these continuity, exactness, sign, measure, adjoint or positivity statements is accepted as an input. General flat LF/native integration, global comparison and elliptic/Hodge and boundary issues remain explicit. [Scope and APIs](I8_CURRENT_COMPARISON_PROGRESS.md).
