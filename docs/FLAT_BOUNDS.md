# IV.3.5–6, IV.3.8–9 · Bounds for primitives on a compact Riemann surface

[日本語](FLAT_BOUNDS.ja.md) · [Four Lean applications](../Examples/FlatBounds.lean) · [Jets and formal series](JET_SERIES.md) · [The elliptic case](ELLIPTIC_LINE.md) · [Ueda theory](UEDA.md)

Let $F\to Y$ be a unitary flat holomorphic line bundle on a compact connected Riemann surface. Consider analytic germs along the **whole zero section** $Z$ in the total space of $F$. The formal principle for line bundles (FPLB) holds exactly when the best constants for solving the linear Čech equations grow at most exponentially in the fiber degree.

```lean
import ANNSUedaBridge.MetricCriterion
import ANNSUedaBridge.BanachPrimitive

open ANNS.ChapterIV.JetTopology
open ANNS.ChapterIV.JetTopology.LinearTube.LinearModel

#check Best.Flat.lemma_3_5
#check theorem_3_6
#check formal_principle_iff_growth
#check surface_formal_principle
#check remark_3_8_disc
#check theorem_3_6_weighted
```

`MetricCriterion` includes all the geometric statements. Use `BanachPrimitive` for the separate closed-range estimate, or `ANNSUedaBridge.SurfacePrinciple` alone for the arithmetic test for FPLB.

## Which statements apply?

* [IV.3.5–6 and (289), pp. 625–627](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=643) are stated for vector bundles over compact reduced complex spaces. The geometric results here cover the **unitary flat line bundle case on a smooth compact curve**. In the notation of the notes $E=F^\vee$, so degree $n$ has coefficients in $F^{-n}$.
* [IV.3.8–9, p. 628](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=646) give the link with small divisors and the effect of changing the metric. [Corollary IV.6.14, p. 656](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=674) states the FPLB criterion for an elliptic curve. [`surface_formal_principle`](../ANNSUedaBridge/SurfacePrinciple.lean) extends this criterion to compact connected Riemann surfaces of any genus under the presentation hypotheses below.

### Inputs for the geometric criterion

The [example file](../Examples/FlatBounds.lean) sets up the instances. Use `P` for a holomorphic line bundle presentation over a compact, connected, Hausdorff, second countable complex curve `b : B.Pure 1`. Supply unitary flatness `h : P.IsUnitaryFlat` and a finite cover `P.U` with both of the following properties.

* `l : PlaneCover P` gives a holomorphic embedding of each patch into the plane.
* `g : Good P.U` says each nonempty finite intersection is contractible.

`surface_formal_principle P b h l g` needs no trivialization of the canonical bundle. For (289) also pass `p : Represents P a` identifying the transition cocycle of those frames. [`ANNS.ChapterIII.FiberExpansion.Line.represents h`](../ANNS/ChapterIII/FiberLineClass.lean) supplies such a pair `⟨a,p⟩`.

## The best constant in (289)

In unitary coordinates write $t_{ij}$ for the transition functions. For a bounded right-hand side $q$ that is exact in the ordinary holomorphic complex, solve

$$
t_{ij}^{-n} f_j-f_i=q_{ij}.
$$

[`Best.Flat.problem B a n`](../ANNSUedaBridge/FlatPrimitive.lean) distinguishes ordinary [solvability](../ANNS/ChapterIII/FiberOverlapEquation.lean) from the bounded primitives used to compute the cost. `Best.Flat.C B a n` implements the [best constant](../ANNSUedaBridge/PrimitiveCost.lean)

$$
C_n=\max(1,\kappa_n),\qquad
\kappa_n=\sup_{q\ne 0}\frac{\inf_{\delta f=q}\|f\|_\infty}{\|q\|_\infty}.
$$

The supremum is zero if there are no nonzero exact right-hand sides. [`Best.Flat.all_finite` and `Best.Flat.lemma_3_5`](../ANNSUedaBridge/FlatPeriodic.lean) give a finite bound at every $n\ge 0$ and a bounded holomorphic solution with norm at most $2C_n\|q\|_\infty$. The [infimum argument](../ANNSUedaBridge/PrimitiveSharp.lean) allows any constant strictly above $C_n$. It requires neither an optimizer nor a linear choice of solutions. Application 1 uses the [Banach space version](../ANNSUedaBridge/BanachPrimitive.lean) for a continuous linear map with closed range.

## From estimates to geometry

[`theorem_3_6 P b h l g p`](../ANNSUedaBridge/FlatCriterion.lean) returns two equivalences. Use `.1` for the first pair and `.2` for the second.

1. The $H^1$ of the sheaf of analytic germs along $Z$ is Hausdorff in its natural topology.
2. [`JetSystem.rhoHat (center V)`](../ANNSUedaBridge/CompletedRestriction.lean) is injective on this $H^1$ with values in the $H^1$ of the completed structure sheaf.
3. `Best.Exponential (Best.Flat.C B a)` holds. There exist $A,B_0>0$ such that $C_n\le A B_0^n$ for every $n\ge1$.

`formal_principle_iff_growth` identifies condition 3 with [FPLB](../ANNSUedaBridge/FormalLineClass.lean). A line bundle formally trivial along $Z$ becomes holomorphically trivial on some smaller neighborhood. [`Best.growth_iff`](../ANNSUedaBridge/PrimitiveGrowth.lean) converts the criterion to an estimate for actual solutions, as in application 2. An unnecessarily large sequence of upper bounds can grow faster than exponentially even if the best constants pass this test.

| Picard class of $F$ | Consequence |
|---|---|
| Finite order | [One bound](../ANNSUedaBridge/FlatPeriodic.lean) works in every degree, including resonant degrees. FPLB holds. |
| Infinite order and $\alpha(F)>0$ | The constants grow at most exponentially. FPLB holds. |
| Infinite order and $\alpha(F)=0$ | Each degree has a finite bound, but no exponential family works. The [class in (245)](../ANNSUedaBridge/CriticalCompletion.lean) is nonzero and formally zero. FPLB fails. |

For infinite order put $d_n=d(0,nc)$ for the unitary character $c$ of $F$. Then [`alpha P h`](../ANNS/ChapterIII/FiberLineRate.lean) is $\liminf d_n^{1/n}$. [`constants_controlled`](../ANNSUedaBridge/FlatCriterion.lean) bounds $C_n$ by $\max(1,K/d_n)$ in positive degrees. [`Best.Flat.lower_distance`](../ANNSUedaBridge/FlatConverse.lean) supplies a lower bound $1/(K'd_n)$. The constants are independent of $n$.

## Changing the norm or the disc

**IV.3.9.** Let $w$ be the ratio of lengths on $E$. [`Best.Flat.Comparable w R`](../ANNSUedaBridge/MetricWeights.lean) requires $R\ge1$ and $R^{-1}\le w(x)\le R$. Both norms in degree $n$ acquire the [pointwise weight](../ANNSUedaBridge/WeightedSup.lean) $w(x)^n$. The [two best constants](../ANNSUedaBridge/MetricCriterion.lean) differ by a factor at most $(R^2)^n$ in either direction. For squared Hermitian norms this is $D^n$ with $D=R^2$. A continuous positive $w$ on $Y$ suffices. Application 3 uses $w=e^f$ for bounded real $f$. Pointwise suprema suffice even for discontinuous weights. The topology defining open neighborhoods stays fixed.

**IV.3.8.** For infinite order and positive rate, [`remark_3_8_disc`](../ANNSUedaBridge/AllModes.lean) starts with a class on a disc bundle `stageDisc i` of radius $r$. It vanishes after restriction to a specified smaller radial domain satisfying [`Overlap.Inside`](../ANNS/ChapterIII/FiberLaurentTails.lean) exactly when its image in the completion vanishes. A disc of radius $0<s<\alpha(F)r$ works. Application 4 recasts this as vanishing of all finite jets.

These tests address injectivity in degree one. They do not imply that all formal classes converge, that $H^1$ is finite-dimensional, or that a nonlinear change of coordinates converges. See [equation (288)](JET_SERIES.md) for an explicit failure of surjectivity in the elliptic torsion case.
