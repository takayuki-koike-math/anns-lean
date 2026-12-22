# IV.3.4 · Which formal classes come from analytic germs?

[日本語](JET_SERIES.ja.md) · [Three Lean examples](../Examples/JetSeries.lean) · [IV.6.14 and the formal principle](ELLIPTIC_LINE.md) · [Ueda theory](UEDA.md) · [Best constants](FLAT_BOUNDS.md)

Let $F\to Y$ be a unitary flat holomorphic line bundle on an elliptic curve. Consider germs along the **whole zero section** $Z$ of its total space. [Example IV.3.4, pp. 624–625](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=642) asks how much of an analytic $H^1$ class its Taylor coefficients remember. Every first cohomology class on a finite thickening has an analytic lift. Whether **every** formal class comes from a single analytic germ depends on the order of $F$.

```lean
import ANNSUedaBridge.FormalTrichotomy

open ANNS.ChapterIV.JetTopology.LinearTube

#check LinearModel.example_3_4
#check LinearModel.example_3_4_injective
#check LinearModel.example_3_4_embedding
#check LinearModel.example_3_4_torsion
#check LinearModel.formula_288_range
```

## Read the comparison map

[`LinearModel.formalMap P b h l`](../ANNSUedaBridge/DiscCompletion.lean) is a continuous complex-linear map

$$
r\colon H^1_{\mathrm{an}}\longrightarrow H^1(Z,\widehat{\mathcal O}).
$$

The source `Germ P` is the locally convex direct limit of first cohomology over shrinking disc bundles. [`cohomology`](../ANNSUedaBridge/EllipticPrinciple.lean) identifies it with first cohomology of analytic germs. The target `(JetSystem.completed (center V)).HOne` carries the [projective limit topology](../ANNSUedaBridge/JetLimitTopology.lean) from the finite thickenings. `formalMap_jet` says that projecting $r(x)$ to order $\mu$ gives `truncate P b h l μ x`.

| Class of $F$ | Injective | Surjective | Topological embedding |
|---|---|---|---|
| Finite order $m\ge 1$ | Yes | No, dense image | No |
| Infinite order, $\alpha(F)>0$ | Yes | Yes | Yes, linear homeomorphism |
| Infinite order, $\alpha(F)=0$ | No | Yes | No |

The first three [declarations](../ANNSUedaBridge/FormalTrichotomy.lean) in the snippet test surjectivity, injectivity and embedding, respectively. `IsOfFinAddOrder (line P)` tests torsion of the Picard class. For a non-torsion class with unitary character $c$, [`alpha P h`](../ANNS/ChapterIII/FiberLineRate.lean) measures $\liminf_{n\to\infty} d(0,nc)^{1/n}$ in the unitary metric. The first Lean example combines the injectivity criterion with IV.6.14. In this model, injectivity is equivalent to the formal principle for line bundles.

## Finite order and equation (288)

Suppose $F$ has **exact** order $m$. Choose a unitary trivialization of $F^m$ and a basis of $H^1(Y,\mathcal O_Y)$. With $u=w^m$ in compatible fiber coordinates, [equation (288), p. 625](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=643) becomes

$$
\mathbb C\{u\}\hookrightarrow\mathbb C[[u]],\qquad
\sum a_k u^k\longmapsto (a_k)_{k\ge 0}.
$$

A jet of order $\mu$ retains the coefficients through $u^{\lfloor\mu/m\rfloor}$. For $m=3$ and $\mu=8$, these are $a_0,a_1,a_2$, coming from fiber degrees $0,3,6$.

* [`example_3_4_torsion`](../ANNSUedaBridge/TorsionFormalPrinciple.lean) takes `hm : 0 < m` and `ord : addOrderOf (line P) = m`. It supplies a single set of compatible coordinates for the analytic space, the completion and every jet. [`PowerGerm.Block m μ`](../ANNSUedaBridge/PeriodicJets.lean) is the coefficient vector `Fin (μ / m + 1) → ℂ`.
* With your own choices of coordinates, use [`formula_288_commutes`, `formula_288_truncates` and `formula_288_range`](../ANNSUedaBridge/FormalSeriesRange.lean). For just the four properties of $r$, [`torsion_properties`](../ANNSUedaBridge/TorsionMapProperties.lean) only needs torsion beyond the common hypotheses.

The second Lean example takes the formal series $\sum k!u^k$. Each finite truncation has an analytic lift by [`truncate_surjective`](../ANNSUedaBridge/LinearTruncation.lean). The lift may depend on $\mu$. The [factorial coefficients](../ANNSUedaBridge/DivergentFormal.lean) grow too fast for any convergent germ to realize them all.

The sequence $N!u^N$ explains the last column of the table. It [tends to zero coefficientwise](../ANNSUedaBridge/FactorialSequence.lean), while the [continuous functional](../ANNSUedaBridge/FactorialContinuity.lean) $\sum a_k u^k\mapsto\sum a_k/k!$ takes the value $1$ on every term. Import `ANNSUedaBridge.FactorialGerms` alone for this [power series argument](../ANNSUedaBridge/FactorialGerms.lean).

## Infinite order and the kernel

[`example_3_4_nontorsion`](../ANNSUedaBridge/ConstantFormalPrinciple.lean) identifies every finite and formal $H^1$ with $H^1(Y,\mathcal O_Y)$. Pullback gives a continuous right inverse to $r$. The kernel of $r$ is the closure of zero in `Germ P`. For positive rate $r$ is a linear homeomorphism. At rate zero the third Lean example uses [`formula_245`](../ANNSUedaBridge/CriticalCompletion.lean) to produce **one nonzero analytic class** vanishing in the completion and at every finite order. Its representative defines a nonzero class on every open neighborhood containing $Z$.

## Inputs for reuse

The [example file](../Examples/JetSeries.lean) sets up the chart and topology instances. As in [IV.6.14](ELLIPTIC_LINE.md), supply a presentation `P` of the line bundle on a finite open cover of a compact, connected, Hausdorff, second countable complex curve `b : B.Pure 1`, unitary flatness `h`, plane embeddings of the patches `l : PlaneCover P`, a trivial canonical class `k : Elliptic.CanonicalZero b` and a good cover `g : Good P.U` for the same patches. The three criteria take `P b h l k g` in that order. The comparison map, its kernel formula and finite jet surjectivity use only `P b h l` and the relevant typeclass instances. These results concern first cohomology of this line bundle model.
