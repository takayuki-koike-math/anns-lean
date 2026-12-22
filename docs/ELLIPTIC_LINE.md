# IV.6.14 · The formal principle on an elliptic line bundle

[日本語](ELLIPTIC_LINE.ja.md) · [Criterion and application](../Examples/EllipticLine.lean) · [A bundle in the kernel](../Examples/EllipticLineWitness.lean) · [Ueda theory](UEDA.md) · [Equation (288)](JET_SERIES.md) · [Equation (289)](FLAT_BOUNDS.md)

Let $F\to Y$ be a unitary flat holomorphic line bundle on an elliptic curve. Work on its total space along the reduced zero section $Z$. [Corollary IV.6.14, p. 656](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=674) characterizes the formal principle for line bundles (FPLB). FPLB means that every holomorphic line bundle near $Z$ that is formally trivial along $Z$ becomes holomorphically trivial on some smaller neighborhood.

```lean
import ANNSUedaBridge.EllipticPrinciple

open ANNS.ChapterIV.JetTopology.LinearTube

#check LinearModel.corollary_6_14
#check LinearModel.hausdorff
#check LinearModel.cohomology
#check finite_criterion
```

## Read the criterion

In the table, $H^1$ means cohomology of **germs along the whole zero section**, with its natural locally convex topology. [`LinearModel.cohomology`](../ANNSUedaBridge/EllipticPrinciple.lean) identifies this space by a continuous linear equivalence with the direct limit over shrinking disc bundles. [`Line.FPLB`](../ANNSUedaBridge/FormalLineClass.lean) expresses the formal principle.

| Class of $F$ | FPLB | $H^1$ Hausdorff | Dimension of $H^1$ |
|---|---|---|---|
| Torsion, including the trivial bundle | Yes | Yes | Infinite |
| Non-torsion, $\alpha(F)>0$ | Yes | Yes | One |
| Non-torsion, $\alpha(F)=0$ | No | No | Infinite |

[`line P`](../ANNS/ChapterIII/FiberLineClass.lean) is the additive Picard class of the bundle and `IsOfFinAddOrder (line P)` means torsion. For the unitary character $c$ of a non-torsion class, [`alpha P h`](../ANNS/ChapterIII/FiberLineRate.lean) is the lower limit of $\operatorname{dist}(0,nc)^{1/n}$ in the [unitary metric](../ANNS/ChapterIII/FiberIntrinsicRate.lean). The [disc calculation](../ANNSUedaBridge/GermTrichotomy.lean) gives the three cases.

The [first example](../Examples/EllipticLine.lean) combines the two equivalences to prove FPLB if and only if $H^1$ is Hausdorff. The second uses [`finite_criterion`](../ANNSUedaBridge/LinearGermCriterion.lean) to detect torsion. Among models satisfying FPLB, the class of $F$ is torsion exactly when $H^1$ is infinite-dimensional.

## Supply the data

Call `LinearModel.corollary_6_14 P b h l k g` or `LinearModel.hausdorff P b h l k g`. The full namespace of `LinearModel` is `ANNS.ChapterIV.JetTopology.LinearTube.LinearModel`.

| Argument | Meaning in the formal statement |
|---|---|
| `P : HolBundle.Presentation B V 1` | [A presentation](../ANNS/ChapterIII/BundlePresentation.lean) with a finite index type `P.I`, fiberwise complex vector spaces, a topology and atlas on the total space, and holomorphic linear trivializations. |
| `b : B.Pure 1` | The base `X` (the curve $Y$) has complex dimension one. It is compact, connected, Hausdorff and second countable. |
| `h : P.IsUnitaryFlat` | The [transitions](../ANNS/ChapterIII/UnitaryPresentation.lean) are locally constant and unitary. |
| `l : PlaneCover P` | Every trivializing open set admits a holomorphic embedding into the plane. [`PlaneOpen.of_chart`](../ANNS/ChapterIII/FiberPlaneOpen.lean) applies to a subset of a one-dimensional chart. |
| `k : Elliptic.CanonicalZero b` | The canonical bundle of the base has zero class. See [`canonical_of_translations`](../ANNS/ChapterIII/FiberCanonicalCharts.lean) and [`curveCanonical`](../ANNS/ChapterIII/FiberEllipticCurve.lean) for ways to obtain it. |
| `g : Good P.U` | Every nonempty finite intersection in this [cover](../ANNS/ChapterII/TopologicalComparisonCochains.lean) is contractible. |

Both cover conditions refer to the same presentation. A call requires this data explicitly. The proof constructs the compatible surface charts and [holomorphic fiber dilation](../ANNSUedaBridge/LineBundleDilation.lean) and proves [smoothness and reducedness of the zero section](../ANNSUedaBridge/RegularZeroSection.lean).

## See the failure for a non-torsion class with zero rate

```lean
import ANNSUedaBridge.AsymptoticPicard

#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.asymptotically_zero
```

The [witness example](../Examples/EllipticLineWitness.lean) obtains a transition cocycle using `FiberExpansion.Line.represents h`. From the [class in (245)](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=572), [exponentiation](../ANNSUedaBridge/AsymptoticPicard.lean) gives a single bundle that is trivial on the completion and at every finite order, yet nontrivial on every neighborhood of the whole zero section. This happens on a neighborhood that is already the total-space model. This direction uses the rate and the cover data directly, with no `CanonicalZero` argument.

The lecture proof connects [Example IV.1.44](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=624), [Proposition IV.3.3](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=642) in degree one and [Corollary IV.6.12, (307)](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=672). In the torsion case FPLB still holds even though [the map in (288)](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=643) is injective and fails to be surjective. FPLB concerns the kernel of formal restriction. It does not assert convergence of every prescribed formal class.
