# Actual Euclidean elliptic analysis and d-bar convolution — v0.34.0

This document records the **v0.34.0 historical scope**. The local statement I.8.39 and periodic convolution bridges described below as remaining were advanced in v0.35.0; see [the current scope](I8_LOCAL_PERIODIC_PROGRESS.md).

This increment adds 23 Chapter I modules, 189 explicit declarations and three downstream examples. No whole numbered statement or Appendix exercise is newly complete; I.8.39 gains a partial analytic step. The active accepted-input registry remains empty. Earlier circle, bundle and geometric results are preserved.

## I.8.29–33: arbitrary dimension and Hilbert fibers

For any finite-dimensional real inner-product base and complete complex Hilbert fiber, [LaplacianSobolev](../ANNS/ChapterI/LaplacianSobolev.lean) proves

`u, Delta u in H^s  <=>  u in H^(s+2)`.

These are mathlib's actual Fourier/Bessel Sobolev distributions. Mathlib uses `Delta = sum D_j^2`; ANNS uses its negative. With the Fourier normalization, `Bessel(2) = 1 - (2*pi)^(-2) Delta`. The coefficient is proved explicitly.

[DistributionRealizations](../ANNS/ChapterI/DistributionRealizations.lean) defines a maximal L2 graph by an equality of actual tempered distributions. The L2 embedding is injective, so the relation is single valued; continuity of the distribution maps proves closedness. A Schwartz intertwiner gives a dense domain. [EuclideanLaplacian](../ANNS/ChapterI/EuclideanLaplacian.lean) identifies the maximal Laplacian domain with H2 and constructs the unique L2 solution of the normalized Poisson equation. The solution gains two Sobolev orders from the right-hand side.

[EuclideanPoissonInverse](../ANNS/ChapterI/EuclideanPoissonInverse.lean) proves that this solution is a bounded linear operator by the closed graph theorem. [Schwartz formulas](../ANNS/ChapterI/EuclideanPoissonSymmetry.lean) identify it with the actual inverse Fourier multiplier for Schwartz data. Integration by parts, density and surjectivity then prove [Poisson self-adjointness](../ANNS/ChapterI/EuclideanPoissonSelfAdjoint.lean), and an invertible real affine graph transformation proves [Laplacian self-adjointness](../ANNS/ChapterI/EuclideanLaplacianSelfAdjoint.lean). Both actual adjoint domains are exactly H2.

The [rank-two complex bundle over a three-dimensional base example](../Examples/EuclideanVectorLaplacian.lean) checks unique solvability, actual adjoint domains and Schwartz representatives. These are flat constant-coefficient results for trivial bundles, allowing arbitrary fiber rank. They do not prove the general nontrivial-bundle or variable-coefficient theorem, compactness of the Euclidean inverse, or Euclidean Fredholmness. No such conclusion is assumed.

## I.8.38 and the analytic step of I.8.39

Following the cutoff/convolution strategy in Appendix pp.849–851:

1. [Noncompact L2 averages](../ANNS/ChapterI/L2GeneralAverages.lean) are actual Bochner integrals of measure-preserving Haar translations. Probability averages contract and converge when their supports concentrate.
2. [Translation of weak derivatives](../ANNS/ChapterI/WeakDerivativeTranslations.lean) uses the Schwartz chain rule and Haar change of variables. Every actual ordered weak derivative graph is closed and translation invariant. [Constant coefficient combinations](../ANNS/ChapterI/ConstantWeakOperators.lean) have the same property, without demanding separate component derivatives in L2.
3. [WeakWirtinger](../ANNS/ChapterI/WeakWirtinger.lean) defines the actual maximal weak d-bar graph as `(D_x + i D_y)/2` on complex Euclidean space. Its closedness, density and preservation under smoothing are proved.
4. [PointwiseMollifiers](../ANNS/ChapterI/PointwiseMollifiers.lean) proves that a compactly supported L2 function convolved with a compact smooth kernel is an actual smooth compactly supported function, and Fubini identifies its L2 class with the Bochner mollifier. No smoothness of the original function is assumed.
5. [SmoothMollifierGraphs](../ANNS/ChapterI/SmoothMollifierGraphs.lean) and [WirtingerMollifierConvergence](../ANNS/ChapterI/WirtingerMollifierConvergence.lean) identify classical derivatives of those smooth functions with the mollified weak L2 derivatives and prove simultaneous L2 convergence. The weak derivatives themselves are not assumed compactly supported.
6. [ConcreteMollifiers](../ANNS/ChapterI/ConcreteMollifiers.lean) constructs a normalized ContDiffBump sequence of outer radius `2^(-k)`. Its smoothness, compact support, nonnegativity, integral one and shrinking support are all proved. Users do not need to supply an approximate-identity existence assumption.
7. [WirtingerL2Energy](../ANNS/ChapterI/WirtingerL2Energy.lean) calculates the real coordinate orthonormal basis and proves the actual Haar L2 identity `(-Delta u,u) = 4 sum ||dbar_j u||^2` for Schwartz functions with Hilbert fibers. [WirtingerMollifierEnergy](../ANNS/ChapterI/WirtingerMollifierEnergy.lean) identifies the derivative with the one above and applies the same formula to the concrete smooth convolutions.

[WirtingerSobolev](../ANNS/ChapterI/WirtingerSobolev.lean) proves the distribution identity `Delta = 4 sum del_j dbar_j`. Combining it with Laplacian reverse regularity proves `u, dbar_j u in H^s => u in H^(s+1)` for every real s and Hilbert fiber. In particular, actual scalar L2 d-bar graphs imply existence of every actual real-direction weak L2 derivative. This is the global Euclidean analytic step of I.8.39; its local nested-open-set statement remains partial.

[DistributionCutoffs](../ANNS/ChapterI/DistributionCutoffs.lean) proves the actual distributional product rule `dbar(a u) = (dbar a) u + a dbar u` for Schwartz cutoffs. [CutoffWirtingerRegularity](../ANNS/ChapterI/CutoffWirtingerRegularity.lean) uses only L2 representatives of the cutoff-weighted d-bar derivatives, not global L2 of the unweighted derivatives. It proves that the cutoff is H1, and that it agrees almost everywhere with the original function on any measurable set where the cutoff is one. This allows arbitrary Hilbert fibers; scalar cutoffs have every real weak L2 derivative. The source's local input data still need a restriction/extension adapter; the original function in this interface is a global L2 class.

See the [weak d-bar example](../Examples/MultidimensionalWeakDbar.lean) and [concrete convolution example](../Examples/SmoothEuclideanMollification.lean).

## Remaining bridges

- Identify Bessel Sobolev spaces with the original chart/partition Sobolev completions in arbitrary dimension. The existing scalar-circle comparison is not a proof of this general statement.
- Implement restriction/extension of local distribution data on nested open sets and admissible source-domain cutoffs, then the source local regularity and smooth representative conclusions. The actual Schwartz cutoff product rule and cutoff-weighted H1 regularity are now proved.
- Connect periodic locally L2 representatives on complex Euclidean space with the existing product-Haar torus L2 classes, and prove that periodized pointwise smooth convolution is the torus Bochner average. Nonzero periodic functions are not globally Euclidean L2.
- Transport d-bar, Euclidean/torus energy integrals and the source metric/trivial-bundle conventions through that quotient. Thus mini-exercise I.8.38 remains partial even though the corresponding Euclidean cutoff results are proved.
- General variable-coefficient symbols, nontrivial bundles, Rellich localization, higher-order Garding estimates and the later geometric Hodge/de Rham chain remain. Authorized smooth triangulation is still uninstantiated and unused.

## Reused mathlib ingredients

The dependency is pinned to the repository's recorded revision. The proof uses mathlib's L2 Fourier transform and Bessel Sobolev theory, finite-dimensional real orthonormal bases, actual tempered-distribution embeddings, the closed graph theorem, Schwartz integration by parts, Fubini, smooth convolution with compact kernels, and normalized ContDiffBump functions. The catalog records concrete declaration names and compiles checks for them. No new global axiom or hidden analytic assumption is introduced.
