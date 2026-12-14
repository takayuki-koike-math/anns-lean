# Local regularity, periodic convolution and variable coefficients — v0.35.0

This document records the **v0.35.0 historical scope**. Torus Haar-L2 energy, matrix principal factors and weak frame changes were advanced in v0.36.0; see [the current scope](I8_MATRIX_TORUS_PROGRESS.md).

This increment adds **32 Chapter I modules, 171 explicit declarations and three public examples**. **Lemma I.8.39 is now proved.** General I.8.29–33 and mini-exercise I.8.38 remain partial in the scopes below. No accepted mathematical input is added; the active registry is empty. All earlier mathematical sources and examples are preserved.

## I.8.39: actual local weak data

The source is ANNS v1.2, printed p.155. Its closure containments are retained: `closure U ⊆ V`, with V open and bounded. For a locally L2 function f on V and smooth representatives g_j of its weak d-bar derivatives, [LocalDbarContinuousData.lemma_I_8_39](../ANNS/ChapterI/LocalDbarContinuousData.lean) produces an L2 representative of each holomorphic weak derivative on U. Continuous g_j already suffice, and the codomain may be any complete complex Hilbert space.

The source's bounded ambient ball implies the boundedness of V used here. No global Euclidean L2 hypothesis on f, separate real weak derivative, or assumed regularity estimate is needed. The output is an actual local weak derivative, expressed by compact test integrals, not merely the existence of an unrelated Sobolev element.

| Step | Proved interface |
| --- | --- |
| Local weak derivative | [LocalWeakWirtinger](../ANNS/ChapterI/LocalWeakWirtinger.lean): compact smooth Schwartz tests supported inside the open set; restriction and support calculus. |
| Local L2 extension | [LocalL2Extension](../ANNS/ChapterI/LocalL2Extension.lean): zero extension defines a genuine global L2 class and agrees with the original function on the restricted measure. |
| Weak localization identity | [LocalDbarCutoff](../ANNS/ChapterI/LocalDbarCutoff.lean): derives the cutoff-weighted distribution equation from the original local test identity. |
| Constructed cutoff | [CompactSchwartzCutoffs](../ANNS/ChapterI/CompactSchwartzCutoffs.lean): a complex Schwartz cutoff equals one near any compact subset of an open set and has compact support inside that open set. |
| Local H1 regularity | [LocalWirtingerRegularity](../ANNS/ChapterI/LocalWirtingerRegularity.lean): constructs a global H1 L2 representative agreeing almost everywhere on each relatively compact subdomain. |
| Original weak derivatives | [LocalWeakDerivatives](../ANNS/ChapterI/LocalWeakDerivatives.lean): transfers the representative's real and holomorphic weak derivatives back to the original local function. |
| Source conclusion | [LocalDbarContinuousData](../ANNS/ChapterI/LocalDbarContinuousData.lean): continuous or smooth d-bar data and the source's nested-open-set conclusion. |

This is an alternative Fourier/Bessel proof. It uses the previously proved Euclidean d-bar Sobolev gain, avoiding a dependence on a still unfinished general geometric Garding theorem or torus Sobolev identification. The all-orders local bootstrap and smooth representative needed for I.8.37/40 are separate remaining work.

The [local regularity example](../Examples/LocalDbarRegularity.lean) applies the public theorem to locally L2 weakly holomorphic data in complex dimension three.

## I.8.38(i)–(ii): actual periodization

The source exercise and Appendix pp.849–851 use locally L2 periodic data on complex Euclidean space. Here the starting datum is an actual class in L2 of the product of period-one circles with product Haar measure.

1. [TorusFundamentalCell](../ANNS/ChapterI/TorusFundamentalCell.lean) proves that every translated half-open unit cube maps measure-preservingly to the torus. The lifted function's Lp norm on that cube equals its torus norm.
2. [TorusLocalLp](../ANNS/ChapterI/TorusLocalLp.lean) proves local Lp of the covering lift. [TorusCompactMeasure](../ANNS/ChapterI/TorusCompactMeasure.lean) bounds the pushforward of volume restricted to any compact set by a finite multiple of Haar measure. [TorusCompactL2](../ANNS/ChapterI/TorusCompactL2.lean) constructs the resulting continuous local L2 pullback.
3. [TorusConvolutionIdentification](../ANNS/ChapterI/TorusConvolutionIdentification.lean) proves that the actual pointwise convolution agrees with the Bochner L2 averaging operator. The proof uses Fubini and density of continuous test functions; [TorusSmoothConvolution](../ANNS/ChapterI/TorusSmoothConvolution.lean) proves that the covering lift is smooth and the descended torus function is continuous.
4. [ComplexTorusCoordinates](../ANNS/ChapterI/ComplexTorusCoordinates.lean) gives a volume-preserving real-coordinate equivalence from complex n-space to real 2n-space. [ComplexTorusLattice](../ANNS/ChapterI/ComplexTorusLattice.lean) explicitly identifies the coordinates with real and imaginary parts and proves periodicity under the standard lattice `(Z+i Z)^n`.
5. [ComplexTorusConvolution](../ANNS/ChapterI/ComplexTorusConvolution.lean) proves the actual complex Lebesgue convolution formula. [ComplexTorusLocalL2](../ANNS/ChapterI/ComplexTorusLocalL2.lean) provides compact local L2 pullbacks and their almost-everywhere representative identities.
6. [LocalConvolutionTests](../ANNS/ChapterI/LocalConvolutionTests.lean) constructs the translated compact Schwartz tests. [LocalConvolutionDerivatives](../ANNS/ChapterI/LocalConvolutionDerivatives.lean) proves that convolution turns the actual local weak d-bar identity into a classical derivative identity. Only local integrability is used; nonzero periodic functions are not treated as global Euclidean L2 functions.
7. [GeneralPeriodicMollifiers](../ANNS/ChapterI/GeneralPeriodicMollifiers.lean) proves periodization, smooth lifted representatives, d-bar commutation, torus L2 convergence and compact local L2 convergence for any family of nonnegative compact smooth complex-space kernels of unit mass whose support radius tends to zero. `periodize_graph_tendsto` includes both the actual classical derivative identity and simultaneous convergence of the function and all its d-bar representatives. `periodize_compact_ae` identifies the local L2 class with the actual convolution integral.
8. [PeriodicDbarConvolution](../ANNS/ChapterI/PeriodicDbarConvolution.lean) supplies the corresponding concrete bump sequence, with all kernel hypotheses proved. Its `smoothSequence_graph_tendsto` and `derivative_compact_ae` expose the actual derivative and convergence together.

The [periodic weak d-bar example](../Examples/PeriodicWeakDbar.lean) checks the two-complex-dimensional case, standard lattice periodicity, local L2 convergence and an arbitrary shrinking kernel family.

The whole exercise remains **partial**. Still required are the native geometric torus metric/trivial-bundle integral and Laplacian energy identity in part (iii), identification with native quotient-manifold derivatives, and descent from an arbitrary a.e. periodic local representative to a torus L2 class. The current interface starts with the torus class and proves the properties of its lift. The earlier Euclidean Schwartz energy formula with the source's sign and factor four remains proved, but is not mislabeled as the native torus formula.

## I.8.29–33: variable principal coefficients and genuine bundle coordinates

For any finite-dimensional real inner-product base and complete complex Hilbert fiber, [VariableScalarLaplacian](../ANNS/ChapterI/VariableScalarLaplacian.lean) defines the actual distribution operator

`P u = a(x) Delta u + c(x) u`.

If a,c and an inverse b of a are temperate multipliers and all three are L-infinity, the maximal L2 domain is exactly Bessel H2. The graph uses equality of actual tempered distributions, and is proved closed. Reverse regularity only needs b,c bounded; a itself need not be bounded for that direction. Mathlib's `Delta` is the positive sum of second derivatives; the sign used for a particular ANNS operator must be reflected in its coefficient a.

[VariableLaplacianEstimate](../ANNS/ChapterI/VariableLaplacianEstimate.lean) constructs an actual H2 representative w of u from a maximal graph pair `P u = v`. With `alpha = |(-(2*pi)^2)^(-1)|`, its proved bound is

`||w||_(H2) <= (1 + alpha*||b||_infinity*||c||_infinity)*||u||_2 + alpha*||b||_infinity*||v||_2`.

[VariablePhaseLaplacian](../ANNS/ChapterI/VariablePhaseLaplacian.lean) takes the nonconstant leading coefficient `exp(i*l(x))` for a real continuous linear functional l. Its norm, inverse, temperate growth and L-infinity membership are proved. The [public example](../Examples/VariablePrincipalLaplacian.lean) checks a rank-three Hilbert fiber and the general H2 estimate.

For lower-order connection terms, [LocalCovariantDbar](../ANNS/ChapterI/LocalCovariantDbar.lean) treats finite continuous matrices `Gamma_j(x)` in `dbar_j f + Gamma_j f = h_j`. Locally L2 f and h_j give the corrected locally L2 d-bar data, hence genuine local H1 representatives and L2 holomorphic weak derivatives in every component.

[BundleLocalDbarRegularity](../ANNS/ChapterI/BundleLocalDbarRegularity.lean) applies this to an actual locally L2 section of a possibly nontrivial vector bundle in its genuine chart/trivialization. The local L2 predicate is the already established cover-independent one. The weak equations are supplied in the chosen frame; a global intrinsic weak connection and its derivative change-of-frame formula are not asserted.

These results do not finish general I.8.29–33. Arbitrary variable matrix principal symbols, arbitrary-order elliptic systems, Bessel/native-chart Sobolev comparison, Rellich localization, global bundle patching and the general geometric adjoint/Fredholm/Green conclusions remain. No compactness or Fredholmness is inferred for the noncompact Euclidean inverse.

## Reuse and verification

The pinned mathlib supplies measure-preserving circle quotients, Haar/Fubini theory, Lp maps under dominated pushforward measures, continuous-map density in Lp, orthonormal-coordinate volume preservation, smooth convolution and cutoffs, tempered multipliers and Bessel Sobolev spaces. Every cataloged mathlib declaration is checked by Lean.

Use `python3 scripts/lookup.py I.8.39` or `python3 scripts/lookup.py I.8.38` to find the exact source numbers, declarations, Appendix pages and remaining clauses. The [catalog](THEOREM_INDEX.md), [input ledger](ASSUMPTIONS.md) and [verification record](VERIFICATION.md) are updated. The declaration scanner now strips nested comments and strings before indexing, fixing the false declaration from prose without changing any earlier mathematical source.

Smooth triangulation remains user-authorized but uninstantiated. Chapter II and the separately archived Round84 handoff are unchanged. I.8 is unfinished; the [roadmap](ROADMAP.md) records the next dependencies.
