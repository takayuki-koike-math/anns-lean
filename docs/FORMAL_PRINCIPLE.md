# Chapter IV · From formal triviality to a holomorphic frame

[日本語](FORMAL_PRINCIPLE.ja.md) · [Ueda theory](UEDA.md) · [The elliptic line bundle model](ELLIPTIC_LINE.md) · [ANNS v1.2, pp. 656–657](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=674)

## IV.6.15 · Strongly 1-convex manifolds

Let $X$ be a strongly 1-convex complex manifold, $C$ its exceptional set, and $M$ a holomorphic line bundle on an open neighborhood of $C$. If $M$ is formally trivial along $C$, it is holomorphically trivial on a possibly smaller neighborhood of the **whole** set $C$. This is the formal principle for line bundles (FPLB). The result guarantees the existence of a holomorphic frame. It makes no convergence claim for a prescribed formal frame.

```lean
import ANNSUedaBridge.AdicFrameIndependence
import ANNSUedaBridge.FormalBundleIff

open ANNS.ChapterIV.JetTopology.FormalPrinciple

#check Bundle.theorem_6_15
#check Bundle.analytic_iff_formal
#check Bundle.isomorphic_iff_formal
#check Transition.theorem_6_15
#check Change.Model.proposition_2_23
#check remark_6_3
```

The [invertible sheaf examples](../Examples/FormalLine.lean) work in arbitrary dimension and codimension. Supply a complex atlas `L` on a Hausdorff second countable space, strong 1-convexity, and a defining ideal `J` with `J.support = compactLocus L.object`. The theorem requires neither coherence of `J` nor reducedness of the structure it defines. Choose an open set `W` containing this support and present the line bundle as a sheaf of modules on `W`.

- [`Bundle.theorem_6_15`](../ANNSUedaBridge/FormalBundlePrinciple.lean) produces an open neighborhood contained in `W` and an isomorphism of the restricted sheaf with the unit module. `Bundle.analytic_iff_formal` gives both directions for an invertible sheaf.
- [`Transition.theorem_6_15`](../ANNSUedaBridge/FormalPrincipleLine.lean) starts with transition functions. A formal frame consists of local units modulo $J^{n+1}$ at every order $n$, with local holomorphic representatives and compatibility under restriction, change of frame and passage to lower orders.
- For a [complex surface with reduced curve as exceptional set](../Examples/RossiPrinciple.lean), `RossiTest.surface_6_15` uses the surface atlas. The curve may be singular or reducible. The examples also show how the Rossi map in (308) detects cohomology at a finite order for a fixed cover.

## IV.2.23 and IV.6.1–5 · Which choices matter?

[IV.2.23](../ANNSUedaBridge/AdicSheafCanonical.lean) gives a canonical isomorphism between the completed structure sheaves for two coherent defining ideals with the same support, compatible with restriction from the ambient structure sheaf. The complex space may be singular or nonreduced. Local inclusions between powers in both directions suffice. Compactness of the center allows uniform exponents.

The [comparison examples](../Examples/AdicInvariance.lean) use the definitions in IV.6.1 on complex manifolds. For IV.6.2 they compare two invertible sheaves on the same neighborhood. Under FPLB a formal isomorphism implies the existence of a holomorphic isomorphism after shrinking. IV.6.3 covers changing the coherent defining ideal while keeping its support fixed. For IV.6.4, `Bundle.example_6_4` gives triviality near a point of a manifold. The [factorial series at a point](ADIC_GERMS.md) shows why a prescribed formal frame need not come from a holomorphic frame.

[IV.6.5 and (301)](../Examples/UedaComparison.lean) construct Ueda’s invertible sheaf using the unitary flat restriction to the center. See the [hypotheses and examples](ADIC_GERMS.md).

## IV.3.2–3 and IV.3.7 · Restricting to finite orders

Here the center is the zero section of a unitary flat line bundle $F$ on a compact Riemann surface $Y$. At cohomological degree $q$ the fiberwise coefficient of order $n$ lies in $H^q(Y,F^{-n})$. A finite thickening uses a finite product of these groups. Completion uses their full product. Restriction to a lower order discards the higher coefficients.

```lean
import ANNSUedaBridge.GlobalInfiniteOrder
import ANNSUedaBridge.TwistedTransitions

open ANNS.ChapterIV.JetTopology.LinearTube

#check FunctionsZero.proposition_3_2
#check FunctionsZero.proposition_3_3
#check FunctionsZero.constantsIso
#check LinearModel.proposition_3_2
#check LinearModel.proposition_3_7_criterion
```

- [Degree zero](../Examples/GlobalSections.lean) needs no finite cover by planar charts. Analytic germs are determined by their coefficients. For a connected base and $F$ of infinite order, all global germs along the zero section are constant.
- [Degree one](../Examples/PowerClasses.lean) uses a finite cover by planar charts. The finite-dimensionality criterion uses a connected base and a good cover. It combines vanishing of the high-degree coefficient groups with the [exponential estimate in (289)](FLAT_BOUNDS.md). See [IV.3.4](JET_SERIES.md) for why the vanishing alone is insufficient.

These comparisons cover $q=0,1$ for this line bundle model. Higher ranks, other bases and general cohomological degrees remain outside this part of the library.
