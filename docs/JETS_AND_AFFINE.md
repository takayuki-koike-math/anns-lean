# Conjugacy jets and affine line bundles

[日本語](JETS_AND_AFFINE.ja.md) · [Extending a jet](#obstruction) · [Affine bundles](#affine) · [Build and reuse](../README.md#build-and-reuse)

Use IV.8.11 to decide whether a fixed conjugacy jet extends by one degree. Use V.4.10 to study growth and constancy of plurisubharmonic functions on an affine line bundle. Both are available through `import ANNS.Ueda`. The examples below also work with the more specific imports shown.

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

### Using the norm of the divisor at infinity

Let $Z$ be the section at infinity in the fiberwise projective compactification, and $r$ the norm of its canonical divisor section. [`theorem_4_10_divisor`](../ANNSUedaBridge/Koike410Divisor.lean) takes the embedding $e$ in a compact Hausdorff space and the local data [`InfinityCharts D e r`](../ANNSUedaBridge/Koike410Chart.lean). In the coordinate $v=1/w_i$, the parametrization $H(x,v)$ agrees with the embedded affine chart for $v\ne0$ and lands at infinity for $v=0$. Locally $r(H(x,v))=|v|G(x,v)$. Both $H$ and $G$ must be continuous at $(x,0)$, with $G(x,0)>0$.

The caller provides this description of the compactification and metric. The proof derives the bounds $a/r\le\Psi\le b/r$ on one punctured neighborhood, for positive $a,b$. In (ii) the hypothesis for real-valued $u$ is $|u|r\to0$ uniformly at infinity.

### How the proof works

1. From the Chern class condition, the proof [chooses unitary frames](../ANNSUedaBridge/AffineUnitary.lean) and uses the [pluriharmonic primitive of V.4.7](FORMAL_SPACES.md#primitives). In these coordinates $\Psi=|w_i+h_i|$ is [independent of the frame](../ANNSUedaBridge/AffineGauge.lean). [Pluriharmonic supporting functions](../ANNSUedaBridge/AffineNorm.lean) also handle its zero set.
2. For constancy, the Lean proof replaces the leaf argument of §4 of the paper with [local contact along holomorphic graphs](../ANNSUedaBridge/AffineContact.lean) and a [maximum principle on compact bands](../ANNSUedaBridge/AffineBand.lean). Among points of maximum it selects one with largest $\Psi$, ruling out interior contact.
3. Over a curve, [weighted local corrections](../ANNSUedaBridge/AffineCost.lean) to $\sqrt{1+\Psi^2}$ and [finite averaging](../ANNSUedaBridge/AffineAverage.lean) yield strict positivity. [Chapter III supplies the Stein criterion](../ANNSUedaBridge/AffineStein.lean). In higher base dimension, [one holomorphic equation cannot isolate a point](../ANNSUedaBridge/AffineOneEquation.lean), giving a contradiction at a [maximum on a compact level](../ANNSUedaBridge/AffineObstruction.lean).
