# IV.2 · Finite jets, inverse limits and stalks

[日本語](JET_LIMIT.ja.md) · [Germs and formal units](ADIC_GERMS.md) · [Ueda theory](UEDA.md) · [ANNS pp. 608–609](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=626) · [pp. 616–617](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=634)

**Does taking the stalk of a completed sheaf give the completed local ring?** At an isolated point of the center, yes. For the line $w=0$ in $\mathbb C^2$, the natural map at the origin is injective but misses some series. The example below detects the difference with coefficients that have no common domain.

```lean
import ANNSUedaBridge.FiniteJetPlaneExample

open ANNS.ChapterIV.JetTopology
open ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.JetStage

#check jet_complex
#check closed_inclusion
#check induced_truncation
#check completionIso
#check preserves_iff
#check preserves_isolated
#check Cylinder.Plane.remark_2_20
#check Cylinder.Plane.not_preserves_jet_limit
#check Cylinder.Plane.all_finite_not_joint
```

## IV.2.1, IV.2.4 and IV.2.21 · A fixed model

Fix a complex space $X$ and a coherent defining ideal $J$ with support $C$ for the quotient $\mathcal O_X/J$. At order $n\ge 0$, the thickening has structure sheaf $\mathcal O_X/J^{n+1}$ on $C$. For $m\le n$ the inclusion of the $m$th thickening into the $n$th is a closed embedding over $X$. Pullback on stalks is truncation.

[`completionIso`](../ANNSUedaBridge/FiniteJetLimit.lean) identifies the completed sheaf on $C$ with the inverse limit of these sheaves of commutative rings. The formalization fixes the ambient space and ideal. Functoriality under changes of model and the general definition of a formal complex space are outside this construction.

At $p\in C$, the inverse limit of the finite stalks is the $J_p$-adic completion of $\mathcal O_{X,p}$. [`preserves_iff`](../ANNSUedaBridge/FiniteJetStalkPreservation.lean) says that the stalk functor preserves this limit precisely when the natural map from the stalk of the completed sheaf to that completed local ring is bijective. See the [finite jet examples](../Examples/FiniteJetLimit.lean).

## IV.2.20 · A line in the plane

For coordinates $(z,w)$ and $J=(w)$, [the plane calculation](../Examples/PlaneCompletion.lean) derives both rings from the holomorphic model. On an open subset $A$ of the $z$-axis the completed sheaf has sections $\mathcal O(A)[[w]]$. The completed local ring at the origin is $\mathcal O_{\mathbb C,0}[[w]]$. The natural map takes germs coefficient by coefficient.

Consider

$$
\sum_{k\ge 1}\frac{w^k}{1-kz}.
$$

Every finite truncation lifts to a holomorphic germ in two variables. The poles $1/k$ approach zero, so no neighborhood of zero works for all coefficients at once. Thus [`all_finite_not_joint`](../ANNSUedaBridge/FiniteJetPlaneExample.lean) gives compatible finite germs that no single element of the stalk of the completed sheaf realizes.

[Completing that stalk](../ANNSUedaBridge/AdicPlaneCompletion.lean) recovers the completed local ring. Convergence in $w$ plays no role here. For the separate obstruction to representing a formal unit by a holomorphic germ, see [the factorial series in IV.2.22 and IV.6.4](ADIC_GERMS.md).
