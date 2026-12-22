# Chapter IV · Holomorphic germs, formal units and Ueda’s invertible sheaf

[日本語](ADIC_GERMS.ja.md) · [The formal principle](FORMAL_PRINCIPLE.md) · [Ueda theory](UEDA.md) · [ANNS pp. 616–617](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=634) · [pp. 648–649](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=666)

## IV.2.20 · Can the coefficients share a neighborhood?

Let $\mathcal O_c$ be the ring of holomorphic germs at $c$ in the complex plane. Taking the stalk of $U\mapsto \mathcal O(U)[[w]]$ gives a subring of $\mathcal O_c[[w]]$. A series lies in the image exactly when all its coefficients have holomorphic representatives on one common neighborhood of $c$.

At $c=0$ consider the formal series

$$
\sum_{k\ge 1} \frac{w^k}{1-kz}.
$$

Each finite list of coefficients has a common domain. The poles $1/k$ approach zero, so the full list has none. The [comparison](../ANNSUedaBridge/AdicHolCounterexample.lean) is injective and fails to be surjective. [Completing the stalk](../ANNSUedaBridge/AdicHolCompletion.lean) in the $w$-adic topology gives the full series ring.

For the [line $w=0$ in $\mathbb C^2$](JET_LIMIT.md), the library derives both rings from holomorphic functions of two variables. Use `CommonDomain.remark_2_20` for the coefficient comparison and `Cylinder.Plane.remark_2_20` for the natural map from the stalk of the completed sheaf to the completed local ring.

```lean
import ANNSUedaBridge.FiniteJetPlaneExample
import ANNSUedaBridge.AdicCoordinate
import ANNSUedaBridge.AdicHolCompletion
import ANNSUedaBridge.AdicStalkPoint

open ANNS.ChapterIV.JetTopology

#check CommonDomain.remark_2_20
#check Cylinder.Plane.remark_2_20
#check CommonDomain.common_iff
#check CommonDomain.completion
#check FormalPrinciple.Change.Model.isolatedEquiv
#check AnalyticLine.example_2_22
#check AnalyticLine.example_2_24
#check AnalyticLine.finite_iso_iff
```

## IV.2.22–24 · Finite jets and completed rings

[IV.2.23](FORMAL_PRINCIPLE.md) compares completed sheaves for coherent ideals with the same support. At an isolated point of the center, [`isolatedEquiv`](../ANNSUedaBridge/AdicStalkPoint.lean) identifies the stalk of the completion with the completion of the local ring.

[IV.2.24](../Examples/HolomorphicJets.lean) illustrates what finite quotients still detect. In a local coordinate $w$ vanishing at $c$, mark the ideal $(w^{k+1})$. Level $n$, starting at zero, uses the quotient by $(w^{(k+1)(n+1)})$. Two such quotients are isomorphic as rings exactly when the exponents agree. In particular, $(w)$ and $(w^2)$ give nonisomorphic quotients at every matching level. Both completed rings identify with $\mathbb C[[w]]$ by Taylor expansion. The extended ideals retain their different multiplicities.

## IV.6.4 · A divergent formal unit

The series $\sum_{n\ge 0} n!\, w^n$ has constant term one and converges only at zero. In [IV.2.22](../ANNSUedaBridge/AdicUnitLifts.lean), every finite truncation lifts to a unit in the holomorphic local ring. No single germ realizes them all. [IV.6.4](../ANNSUedaBridge/FormalFactorialRadius.lean) uses this example alongside local triviality of an invertible sheaf at a point of a complex manifold. Existence of a holomorphic frame near the point gives no guarantee that a prescribed formal frame converges.

```lean
import ANNSUedaBridge.FormalFactorialRadius
import ANNSUedaBridge.UedaReducedDivisor
import ANNSUedaBridge.UedaUnitaryCriterion

open ANNS.ChapterIV.JetTopology

#check LinearTube.PowerGerm.example_6_4
#check LinearTube.PowerGerm.summable_factorial_iff
#check ComparisonLine.ueda_sheaf
#check ComparisonLine.definition_6_5
#check ComparisonLine.decomposition
#check ComparisonLine.ueda_trivial_iff
```

## IV.6.5 · Ueda’s invertible sheaf

Let $f:T\to R$ be a morphism of complex spaces, injective on points, with $T$ compact. Assume that an invertible sheaf $L$ on $R$ pulls back to a unitary flat line bundle on $T$. [`ueda_sheaf`](../ANNSUedaBridge/UedaComparisonTheorem.lean) takes these data without a smoothness or dimension assumption.

1. Choose a unitary flat extension $A$ of the restriction to a neighborhood of the image of $T$.
2. Form $L\otimes A^\vee$ on a common neighborhood. Its pullback to $T$ is trivial by [equation (301)](../ANNSUedaBridge/UedaTensorFormula.lean).
3. Changing the extension gives isomorphic sheaves after shrinking around the whole center. The class in the direct limit of neighborhood Picard groups is therefore well defined.

[`definition_6_5`](../ANNSUedaBridge/UedaInvertibleClass.lean) is a group homomorphism on germs of line bundle classes whose restriction is unitary flat. [`decomposition`](../ANNSUedaBridge/UedaComparisonSplitting.lean) splits this group into the kernel of restriction and the unitary flat classes on $T$. [`ueda_trivial_iff`](../ANNSUedaBridge/UedaUnitaryCriterion.lean) says the comparison class vanishes exactly when $L$ is unitary flat on some smaller neighborhood. These statements use the separation hypothesis `[T3Space R.space]`. See the [Lean examples](../Examples/UedaComparison.lean) for the arguments and the normal bundle calculation for a smooth curve in a surface.
