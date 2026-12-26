# Ueda classes, jet lifting and affine line bundles

[日本語](JETS_AND_AFFINE.ja.md) · [Defining functions](#defining-functions) · [Transverse comparisons](#comparison-jet-lifting) · [Extending a jet](#obstruction) · [Affine bundles](#affine) · [Build and reuse](../README.md#build-and-reuse)

Use IV.8.1 to test whether a defining system along a curve in a surface lifts to the next order. IV.8.8 and IV.8.11 address lifting comparison and conjugacy jets. V.4.10 gives growth and constancy results for plurisubharmonic functions on affine line bundles. Use `import ANNS.Ueda` for all four results or the individual imports below.

<a id="defining-functions"></a>

## IV.8.1 · The obstruction to lifting a specified defining-function system

[ANNS p. 663](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=681) · [`proposition_8_1_local`](../ANNSUedaBridge/Ueda81ArbitraryLifts.lean#L66)

For a smooth compact curve in a Hausdorff complex surface, fix a unitary flat extension of the conormal line and a defining system of order μ ≥ 1. Its obstruction lies in H¹ with coefficients in Hom(I/I², I^(μ+1)/I^(μ+2)), equivalently the μ-th tensor power of the conormal line. It is independent of the local lifts and vanishes exactly when a system of order μ + 1 restricts to the given one.

`FlatData.proposition_8_1_local` proves that local lifts exist on some cover. On any cover where lifts are given, their differences compute the same class. Give `F : D.DefiningMap n` with μ = n + 1. `F.ueda_zero_iff hs hc` expresses the lifting criterion as equality of morphisms of sheaves. Composing a lift with the natural quotient must give F. The representing cocycle takes [wᵢ] to [Tᵢⱼ wⱼ − wᵢ] modulo I^(μ+2). This uses the sign ψⱼ − ψᵢ. See `class_sign` for comparison with (312).

For an input in local frames use `FlatData.DefiningJet`. For explicit defining equations use `System` and `SameJet`. This covers curves in surfaces and does not address higher codimension. For an existing `A.Order (n+1)`, `definingMap` constructs the morphism. Use `definingMap_lifts` to recover the one-step lifting criterion for the same coordinates.

```lean
import ANNSUedaBridge.Ueda81ArbitraryLifts
import ANNSUedaBridge.Ueda81AtlasComparison
import ANNSUedaBridge.Ueda81FirstComparison

#check ANNS.ChapterIV.SmoothCurve.System.FlatData.proposition_8_1_local
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.proposition_8_1
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.ueda_zero_iff
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.ueda
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.DefiningMap.equivalence
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.uedaClassHom_zero
#check ANNS.ChapterIV.SmoothCurve.System.homCycle_value
#check ANNS.ChapterIV.SmoothCurve.System.proposition_8_1
#check ANNS.ChapterIV.SmoothCurve.System.class_sign
#check ANNS.ChapterIV.SmoothCurve.System.definingMap_comparison
#check ANNS.ChapterIV.SmoothCurve.System.definingMap_lifts
#check ANNS.ChapterIV.SmoothCurve.System.FlatData.Represents.unique_comparison
```

<a id="comparison-jet-lifting"></a>

## IV.8.8 · Lifting a prescribed transverse comparison by homogeneous corrections

[ANNS p. 669](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=687) · [`lemma_8_8`](../ANNSUedaBridge/LiftComparison.lean#L73)

Fix the first-order comparison and the permissible component lifts, which form affine spaces with the given directions. Suppose every element of Ker δν for ν ≥ 2 is represented by homogeneous vector polynomials Q of degree ν with complex constant coefficients. The polynomials intertwine the arrow matrices, and postcomposition by X ↦ X + Q(X) preserves permissibility. If natural comparisons exist at every positive order, each prescribed order-μ comparison lifts to order μ + 1.

For a diagram D, `D.T μ` uses tuples of global sections on the actual finite jets. An allowed component comes from an inverse source automorphism. The arrow equations include the prescribed restrictions. `D.AffineLifts` records the permitted translates and `D.Represented` supplies the equivariant corrections. Apply `D.lemma_8_8 hM hQ hne μ hμ u` to lift the chosen comparison `u`. The proof changes a higher jet successively in degrees 2 through μ. The conclusion is about finite orders. It does not give analytic convergence.

```lean
import ANNSUedaBridge.LiftComparison

#check ANNS.ChapterIV.ComparisonJet.Diagram.lemma_8_8
#check ANNS.ChapterIV.ComparisonJet.Diagram.T
#check ANNS.ChapterIV.ComparisonJet.Diagram.AffineLifts
#check ANNS.ChapterIV.ComparisonJet.Diagram.Represented
#check ANNS.ChapterIV.ComparisonJet.Diagram.InKernel
#check ANNS.ChapterIV.ComparisonJet.Diagram.restrict
```

<a id="obstruction"></a>

## IV.8.11 · The obstruction to extending a fixed jet

[ANNS pp. 677–678](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=695) · [Seven examples](../Examples/SchroederJets.lean)

```lean
import ANNSUedaBridge.SchroederLiftingCriterion

open ANNS.ChapterIV.Conjugacy

#check proposition_8_11
#check proposition_8_11_germ
#check Fixed.comparison_class
#check Fixed.differences_of_lifts
#check Fixed.unique_formal
#check Fixed.formal_with_inverse
```

Let $f$ be a holomorphic germ fixing $0$ with multiplier $\lambda\ne0$. Fix $n\ge2$ and a conjugacy through degree $n-1$ tangent to the identity. The index $n$ is $\mu$ in the notes. In Lean, `Jet n` records the coefficients of degrees $0,\ldots,n-1$.

Choose [`proposition_8_11`](../ANNSUedaBridge/SchroederProposition.lean) if you have the jet and its polynomial representative. Use [`proposition_8_11_germ`](../ANNSUedaBridge/SchroederLiftingCriterion.lean) if you have a holomorphic representative $h$ with $h(0)=0$, $h'(0)=1$ and the expansion (318),

$$
f(h(w))-h(\lambda w)=r w^n+O(w^{n+1}).
$$

Replacing $h$ by $h+bw^n$ changes $r$ to $r-(\lambda^n-\lambda)b$. Hence a correction extends the conjugacy by one degree exactly when $(\lambda^n-\lambda)b=r$, as in (319). The class in (320) is

$$
[r/\lambda]\in\mathbb C/\operatorname{im}\delta_n,\qquad
\delta_n(b)=(\lambda^{n-1}-1)b.
$$

This class depends only on the **fixed lower jet**. It vanishes exactly when an extension exists. Once one correction is fixed, the differences of all corrections from it fill $\ker\delta_n$. [`Fixed.comparison_class`](../ANNSUedaBridge/SchroederJetDiscrepancy.lean) identifies the same class using the inverse germ in the comparison of the notes.

For degree two, take $h(w)=w$ and try $w+bw^2$. The [examples](../Examples/SchroederJets.lean) check all three possibilities modulo $w^3$.

| Germ $f(w)$ | Correction |
| --- | --- |
| $2w+w^2$ | Only $b=1/2$ works. |
| $w+w^2$ | No $b$ works. |
| $w$ | Every $b$ works. |

For $\lambda^{n-1}\ne1$, the correction is unique. In the [resonant case](../ANNSUedaBridge/SchroederJetCases.lean), every coefficient works if $r=0$, and none works otherwise. When $\lambda$ is not a root of unity, [`Fixed.unique_formal` and `Fixed.formal_with_inverse`](../ANNSUedaBridge/SchroederJetCompatible.lean) give the unique formal conjugacy with this jet and a two-sided formal inverse. **Convergence of these series requires a separate argument.**

<a id="affine"></a>

## V.4.10 · Koike–Ueda on affine line bundles

[ANNS pp. 737–739](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=755) · [Affine coordinates](../Examples/Koike410Applications.lean) · [Divisor norm](../Examples/Koike410Scale.lean)

The result is due to T. Koike and T. Ueda, [*Plurisubharmonic Functions on Affine Line Bundles over Compact Kähler Manifolds*](https://ems.press/journals/prims/articles/14298791), Publ. RIMS **61** (2025), 139–152, Theorems 1.1–1.3.

Let $A\to M$ be a holomorphic affine line bundle over a compact connected Kähler manifold of complex dimension $n$. Write $L$ for the line bundle defined by the linear parts of the transition functions. Assume $c_1(L)$ is torsion in integral cohomology and $A$ has no holomorphic section. The latter is the nonvanishing of the translation class, expressed as a condition on sections.

```lean
import ANNSUedaBridge.Koike410Divisor

open ANNS.ChapterV.Affine

#check Presentation
#check theorem_4_10
#check InfinityCharts
#check theorem_4_10_divisor
```

### Using affine coordinates

[`D : Presentation B J L`](../ANNSUedaBridge/AffinePresentation.lean) specifies the projection, local holomorphic coordinates $w_i$ and inverse charts, frames of $L$ and affine transition laws $w_i=\rho_{ij}w_j+a_{ij}$. The frames may be arbitrary holomorphic frames. For this version, `import ANNSUedaBridge.AffineTheorem` suffices.

Set `h := theorem_4_10 g hg ht hn`, where `g` is the Kähler metric, `hg` proves its Kähler condition, `ht : LinearPart.Torsion L` and `hn : ¬ D.HasSection`. The [conclusions](../ANNSUedaBridge/AffineTheorem.lean) are as follows.

| ANNS | Paper | Lean | Conclusion |
| --- | --- | --- | --- |
| (i) | 1.1 | `h.exhaustion` | A continuous plurisubharmonic exhaustion, smooth near infinity, with two-sided linear growth in the fiber coordinate. |
| (ii) | 1.3 | `h.rigid` | A plurisubharmonic function of sublinear growth near infinity is constant on a smaller punctured neighborhood. |
| (iii), $n=1$ | 1.2(1) | `h.curve h₁` | A smooth strictly plurisubharmonic exhaustion of the same order on all of $A$, and Steinness of $A$. |
| (iii), $n\ge2$ | 1.2(2) | `h.high h₂` | There is no real-valued strictly plurisubharmonic function on all of $A$. |

Here `h₁ : n = 1` and `h₂ : 2 ≤ n` refer to the base. [`FirstOrder`](../ANNSUedaBridge/AffineOrder.lean) gives common bounds on each finite shrinking of the base cover. For [`BelowFirst`](../ANNSUedaBridge/AffineCompare.lean), an upper bound $u\le\varepsilon|w_i|$ near each base point for every $\varepsilon>0$ and all sufficiently large $|w_i|$ suffices. In (ii) the caller specifies a compact Hausdorff space containing $A$ by an embedding and an open neighborhood of its complement. The function may take the value $-\infty$.

### Constructing the compactification and the radius

Use [`theorem_4_10_compactified g hg ht hn`](../ANNSUedaBridge/Koike410PCompactified.lean) with the same inputs as `theorem_4_10`. It constructs the compactification and a continuous radius $r$ that vanishes exactly on the section at infinity. `Conclusions` gives (i)–(iii) with growth measured by $1/r$. In (ii), $u$ is real-valued and $|u|r\to0$ uniformly at infinity.

```lean
import ANNSUedaBridge.Koike410PSmoothTheorem

open ANNS.ChapterV.Affine.Projective

#check theorem_4_10_compactified
#check Conclusions
#check compactification
#check regular_infinity
#check transition_chart
#check regular_change
#check norm_param
#check frame_pos
#check frame_continuous
#check theorem_4_10_smooth
#check MetricRadius
#check smooth_factor
#check smooth_square
#check MetricRadius.conclusions
```

[`compactification`](../ANNSUedaBridge/Koike410PDense.lean) identifies the affine bundle with a dense open subset of `Total D`. The projection and the section at infinity are holomorphic. In reciprocal coordinates $v_i=1/w_i$, the section is $v_i=0$. Over $U_i\cap U_j$ the [change of coordinates](../ANNSUedaBridge/Koike410PAnalyticOverlap.lean) is holomorphic wherever its denominator is nonzero, including at $v_j=0$.

$$
v_i=\frac{v_j}{\rho_{ij}(x)+a_{ij}(x)v_j}.
$$

[`norm_param`](../ANNSUedaBridge/Koike410PLocalNorm.lean) gives $r=|v_i|G_i$ locally, including at $v_i=0$. The [factor $G_i$](../ANNSUedaBridge/Koike410PNorm.lean) is positive and continuous. This estimate requires no smoothness of $G_i$.

[`theorem_4_10_smooth`](../ANNSUedaBridge/Koike410PSmoothTheorem.lean) chooses $G_i$ smooth and positive and proves that $r^2$ is smooth even across the section at infinity. The norm $r$ itself is continuous there. For any other $r$ satisfying `MetricRadius D r` on this compactification, `MetricRadius.conclusions` gives (i)–(iii) for that choice.

#### Ueda type of the section at infinity

When the base is a curve, the section at infinity is a smooth curve in a complex surface. The reciprocal coordinate generates its defining ideal at each point. [`Ruled.definingCover`](../ANNSUedaBridge/Koike410PGenerator.lean) packages these functions for use in Ueda theory.

Under the hypotheses of V.4.10, [`Ruled.type_one_intrinsic`](../ANNSUedaBridge/Koike410PFiniteType.lean) shows that this curve has Ueda type one. Flat frames give a system of order one. A system of order two would produce a global holomorphic section of the original affine bundle, contradicting the hypothesis.

[`Ruled.affine_and_ueda`](../ANNSUedaBridge/Koike410PBothTheorems.lean) uses one radius $r$ for V.4.10 and [V.4.6](UEDA.md). For each $a>1$ there is a strictly plurisubharmonic function comparable to $r^{-a}$ on a punctured neighborhood of the section. If $0<d<1$ and a real-valued plurisubharmonic function $u$ satisfies $u r^d\to 0$ at the section, then $u$ is constant on a smaller punctured neighborhood.

```lean
import ANNSUedaBridge.Koike410PBothTheorems

open ANNS.ChapterV.Affine.Projective

#check Ruled.smooth
#check Ruled.generates
#check Ruled.definingCover
#check Ruled.first
#check Ruled.section_of_order
#check Ruled.type_one_intrinsic
#check Ruled.affine_and_ueda
```

### Using the norm of the divisor at infinity

If you already have an embedding $e$ into a compact Hausdorff space and local norm data [`InfinityCharts D e r`](../ANNSUedaBridge/Koike410Chart.lean), use [`theorem_4_10_divisor`](../ANNSUedaBridge/Koike410Divisor.lean). For the norm $r$ of the canonical divisor section, the proof gives $a/r\le\Psi\le b/r$ on a punctured neighborhood for some $a,b>0$.

### How the proof works

1. From the Chern class condition, the proof [chooses unitary frames](../ANNSUedaBridge/AffineUnitary.lean) and uses the [pluriharmonic primitive of V.4.7](FORMAL_SPACES.md#primitives). In these coordinates $\Psi=|w_i+h_i|$ is [independent of the frame](../ANNSUedaBridge/AffineGauge.lean). [Pluriharmonic supporting functions](../ANNSUedaBridge/AffineNorm.lean) also handle its zero set.
2. For constancy, the Lean proof replaces the leaf argument of §4 of the paper with [local contact along holomorphic graphs](../ANNSUedaBridge/AffineContact.lean) and a [maximum principle on compact bands](../ANNSUedaBridge/AffineBand.lean). Among points of maximum it selects one with largest $\Psi$, ruling out interior contact.
3. Over a curve, [weighted local corrections](../ANNSUedaBridge/AffineCost.lean) to $\sqrt{1+\Psi^2}$ and [finite averaging](../ANNSUedaBridge/AffineAverage.lean) yield strict positivity. [Chapter III supplies the Stein criterion](../ANNSUedaBridge/AffineStein.lean). In higher base dimension, [one holomorphic equation cannot isolate a point](../ANNSUedaBridge/AffineOneEquation.lean), giving a contradiction at a [maximum on a compact level](../ANNSUedaBridge/AffineObstruction.lean).
