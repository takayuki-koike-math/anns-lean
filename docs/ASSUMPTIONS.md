# Assumptions and trust boundaries

**v0.62.0 has ten conditional numbered entries in Chapter III.** The [input registry](external-inputs.json) records seven mathematical inputs passed as explicit Lean arguments. The axiom audit checks the proof under those hypotheses. Formula (164) is indexed separately and shares its input with III.2.57.

| Numbered entries in §III.2 | External input |
|---|---|
| 55 | [Triangulation adapted to real analytic zero sets](#real-analytic-triangulation) |
| 57 | [Local resolution of a principal ideal](#local-principal-resolution) |
| 71 | [Local principalization of coherent ideals](#local-principalization) |
| 72, 96, 98, 99, 103 | [Desingularization of reduced complex spaces](#desingularization-tower) |
| 88 | [The disk criterion at singular points](#singular-disk-criterion) |
| 103 | [Analyticity of Lelong upper level sets at positive rational thresholds](#siu-rational-levels) |
| 113 | [Global regularization of singular line bundle metrics](#global-regularization) |

**v0.61.0 (2026-12-19) added III.2.73–95.** The only conditional entry among those 23 was the general converse of the [disk criterion in III.2.88](#singular-disk-criterion). The forward implication on any complex space and the converse for upper semicontinuous functions on spaces with smooth reduction are proved without that input.

**Oka 0.1135.0 adds [five results on hypercohomology](OKA.md#hypercohomology-of-complexes).** The guide lists the properness, coherence and flatness assumptions separately for each result.

For [generic base change](../Examples/OkaGeneric.lean), the following assumptions apply. The map is proper on the support of the coherent sheaf. A reduced base gives a dense open set on which the conclusion holds in all degrees. On an arbitrary base the [stratified statement](OKA.md) concerns the family on a stratum and further base changes. It makes no general claim that the initial comparison with the original family is an isomorphism.

**v0.58.0 added [Oka 0.750.0](OKA.md).** Top-degree base change assumes properness on the support of a coherent sheaf and a dimension bound on the intersection of the support with the fibres over the image of the new base. It does not assert base change in lower degrees. For interpolation on infinitesimal fibres the base is Stein and the interpolation set is closed and discrete. See the [individual hypotheses](OKA_INDEX.md).

**v0.57.0 added a [triangulation theorem for compact Riemann surfaces](RIEMANN.md).** It assumes a compact Hausdorff space with a complex manifold structure modeled on ℂ. It proves topological triangulability without a connectedness hypothesis or an external triangulation theorem. It gives no compatibility guarantee for prescribed analytic subsets. III.2.55 still needs a triangulation adapted to the prescribed sets.

**v0.56.0 added 42 numbered entries in Chapter III.** Two of these use external mathematical inputs. Lean checks the implications with explicit parameters. The existence assertions themselves remain assumptions. The [registry](external-inputs.json) records their types, references and uses. The [examples](../Examples/RealAnalyticTools.lean) and [Japanese guide](REAL_ANALYTIC_TOOLS.ja.md) distinguish the versions with and without those inputs.

<a id="real-analytic-triangulation"></a>

### III.2.55 and applications of III.2.56

[RealTriangulation](../ANNS/ChapterIII/AnalyticTriangulation.lean) is the part of [Lo1, §3, Theorem 2, p. 464] used for real analytic zero sets. In a Hausdorff second-countable space with the specified real analytic atlas of even real dimension, a finite family of such sets admits a triangulation in which each set is a union of open simplices. III.2.55 uses this input for analytic subsets of a complex manifold of fixed dimension. The proof constructs compatible subcomplexes and proves finiteness under compactness.

[Remark III.2.56](../ANNS/ChapterIII/AnalyticNeighborhood.lean) is indexed for `remark_2_56`, which takes a compatible triangulation as data. It yields strong deformation retract neighborhoods and, in the compact case, finite generation of integral singular homology in all degrees. The applications `analytic_pair` and `compact_homology` use `RealTriangulation` to obtain the required triangulation. The [smooth triangulation question in Chapter I](#smooth-triangulation-status) remains separate.

<a id="local-principal-resolution"></a>

### III.2.57 and formula (164)

[PrincipalResolution n](../ANNS/ChapterIII/PrincipalResolution.lean) specifies the local principal case of III.2.71, following [BM1, Remark 1.8 and Theorem 1.10]. For a nonzero holomorphic germ vanishing at the center, it supplies a proper map to a neighborhood, surjective off the zero set, with a monomial normal form over the central fiber. This input supplies no derivative estimates. The [gradient inequality](../ANNS/ChapterIII/GradientInequality.lean) is derived from it for a finite-dimensional real normed space. At noncritical points and in real dimension at most one, `noncritical` and `small_dimension` give the inequality without this input.

The proof [`GradientBridge.principal_resolution`](../ANNS/ChapterIII/PrincipalizationGradient.lean) derives `PrincipalResolution n` in every dimension from [the input of III.2.71](#local-principalization). It applies local principalization to a single function on a connected ball, with a singleton as the compact set. The [examples](../Examples/GradientFromResolution.lean) show how to use this path to the gradient inequality. One of these two resolution inputs suffices in the general case.

<a id="local-principalization"></a>

### III.2.71 and formula (168)

[`PrincipalizationInput`](../ANNS/ChapterIII/PrincipalizationInput.lean) assumes the local construction in [BM1, Remark 1.8 and Theorem 1.10] and [Wl, Theorem 2.0.3]. Start with a coherent ideal on a complex manifold that is nonzero on each connected component. Near any prescribed compact set, the input supplies a finite sequence of blowups with smooth closed centres above the support, a smooth output, an invertible extended ideal and a zero set with simple normal crossings. The support here is the locus where the ideal is not the unit ideal.

[III.2.71](../Examples/LogResolutions.lean) derives a proper modification that is an isomorphism off the support. Given a log resolution, [formula (168)](../ANNS/ChapterIII/LogResolution.lean) identifies the unique effective Cartier divisor defining that extended ideal with simple normal crossings. The formula is indexed for this implication. The existence of a log resolution near the compact set remains conditional.

<a id="desingularization-tower"></a>

### III.2.72

[`DesingularizationInput`](../ANNS/ChapterIII/DesingularizationInput.lean) assumes a smooth source and a locally finite tower over a reduced complex space. The tower controls both the successive maps and the maps from the final space over compact subsets. The proof gives a proper modification, an isomorphism over the regular locus and stabilization over relatively compact open sets. A compact singular locus suffices for a finite sequence. These conclusions require no additional principalization input.

Making the inverse image of the singular locus a simple normal crossings set is a further step. For a compact space the [examples](../Examples/Desingularization.lean) use the local principalization input. When only the singular locus is compact, this step uses `PrincipalizationWithGluing`, which includes gluing to the identity away from the support.

### III.2.96, 98, 99 and 103 on currents of integration

[III.2.96](../ANNS/ChapterIII/AnalyticIntegration.lean) uses desingularization for the general existence of the current of integration over a pure-dimensional analytic subset. The smooth and zero-dimensional cases are unconditional. [III.2.98](../ANNS/ChapterIII/WeilIntegration.lean) sums the currents of prime components of a Weil divisor. For smooth components or in ambient dimension at most one, existence is proved directly. Given the divisor current, the [Lelong–Poincaré formula in III.2.99](../ANNS/ChapterIII/LelongPoincareManifold.lean) needs no resolution. The same distinction applies to the integration currents in [III.2.103](#siu-rational-levels).

<a id="singular-disk-criterion"></a>

### III.2.88 and the maximum principle

The [Fornæss–Narasimhan disk criterion](../Examples/HolomorphicDiskCriterion.lean) tests an upper semicontinuous function with values in ℝ ∪ {−∞} by pulling it back along every holomorphic map from the unit disk. Plurisubharmonicity implies subharmonicity on every such disk. The [converse for smooth reduction](../ANNS/ChapterIII/DiskCriterionSmooth.lean) also needs no external input.

For the general converse, [SingularDiskInput](../ANNS/ChapterIII/DiskCriterionSingular.lean) assumes the following part of [FN] and [GPR, Chapter V, Theorem 1.5]. At a singular point of a reduced local model defined by a coherent ideal in a domain, the disk test gives a germ of a plurisubharmonic extension. The Lean proof treats regular points, changes of local presentation and passage to the reduction. See [the Japanese guide](DISK_CRITERION.ja.md).

The [maximum principle and constancy](../Examples/ComplexMaximumPrinciple.lean) in III.2.90–91 use finite projections and decreasing approximation. Neither requires desingularization or the singular disk hypothesis. Starting only with a disk test on a compact connected space adds the hypothesis in the general case, as the [two examples](../Examples/Potentials.lean) show. The [triple point counterexample](../Examples/TriplePointCounterexample.lean) in III.2.92 constructs both extensions directly.

<a id="siu-rational-levels"></a>

### III.2.103 and Siu decomposition

[`Siu.theorem_2_103_of_analyticity`](../ANNS/ChapterIII/SiuViaLocalPotentials.lean) uses [desingularization](#desingularization-tower) and [`Siu.AnalyticInput`](../ANNS/ChapterIII/SiuAnalyticInputs.lean). The latter assumes the part of [De3, Theorem (2.10)] asserting that the locus where the Lelong number of a positive closed (1,1)-current is at least q is analytic for every positive rational q. Lean derives the result for all positive real thresholds. III.2.118 supplies the local potentials.

Use `with_given_terms` for specified integration currents or `smooth_primes` for smooth prime components. Both require only the analyticity input. On curves, [`theorem_2_103_curve`](../Examples/SiuPotentialComparison.lean) proves the decomposition and uniqueness without either input.

<a id="global-regularization"></a>

### III.2.113 and the Hörmander estimate (187)

[`RegularizationInput`](../ANNS/ChapterIII/GlobalRegularizationInput.lean) specifies the case of [De1, Theorem 9.1, pp. 504–505] used here. On a Kähler manifold with a smooth plurisubharmonic exhaustion, assume that a singular line bundle metric with curvature at least εω admits smooth metrics increasing to it almost everywhere. Their curvatures must be at least (ε − δᵢ)ω, where ε is positive and continuous and the nonnegative continuous errors δᵢ share a continuous majorant and tend to zero almost everywhere.

[`theorem_2_113`](../ANNS/ChapterIII/SingularHormanderTheorem.lean) derives solvability and the estimate. Use `solve_measured` with a given regularization or [`theorem_2_113_smooth`](../Examples/SingularHormander.lean) when the metric agrees almost everywhere with a smooth one. Both avoid the external input.

### Formulas and numbered entries

Use parentheses for the exceptional multiplicities in the cusp example, III.2.(169). The separate numbered result III.2.169 gives Grauert’s direct image theorem.

In the [supplement](CHAPTER_III_SUPPLEMENT.md), `III.2.(164)` through `III.2.(168)` refer to the gradient estimate, local frames, the exceptional multiplicity, pushforward and the resolved ideal. The numbered items `III.2.164` through `III.2.168` concern, respectively, vanishing ideals, Oka–Cartan, the topology of sections, Oka’s third coherence theorem and normalization of a cusp. Of these five numbered items, III.2.164 and [III.2.165](../Examples/OkaCartanSpaces.lean) are included. Formula (174) concerns Lelong numbers, while [III.2.174](../ANNS/ChapterIII/CartanSerreNumber.lean) concerns Cartan–Serre finiteness.

## Earlier releases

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

`Verification/AxiomAudit.lean` checks every exported declaration in the `ANNS` and `Oka` namespaces, including definitions and generated auxiliaries, with Lean's `collectAxioms`. Its allowlist is exactly:

- `propext`;
- `Classical.choice`;
- `Quot.sound`.

These are the classical foundations used by Lean/mathlib, not extra analytic theorems. `sorryAx`, new global axioms, and executable reduction axioms are rejected. `scripts/verify.py` also scans the mathematical source and examples for proof placeholders, `axiom`, `unsafe`, and `native_decide`. A clean textual scan alone would not establish the same assurance as the transitive compiled-environment audit.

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

## Separate Siegel project

II §1 is outside the current package's imports. A separately maintained source tree containing `SiegelMajorant.theorem_II_1_1` and `SiegelMajorant.theorem_II_1_1_exists` was located. The user reports that project passes. This package does not count it as freshly verified or reproduce its proofs. A pinned dependency and a checked adapter should be added when the intended release of that project is selected.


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
