# Elliptic suspensions and Ueda type

[日本語](SUSPENSION.ja.md) · [Ueda theory for curves](UEDA.md) · [Worked examples](../Examples/UedaSuspension.lean)

Start with an analytic germ $f$ fixing zero, with $\mu=f'(0)\ne0$. The suspension in
[ANNS (309), p. 657](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=675)
has marked holonomies $\mathrm{id}$ and $f$.
To find the Ueda type when $\mu$ has finite order, compute the first nonzero term of
$f^{\circ q}(w)-w$ for **any** $q>0$ with $\mu^q=1$.

```lean
import ANNSUedaBridge.FrameReturn
import ANNSUedaBridge.QuadraticSuspension

open ANNS.ChapterIV.Suspension ANNS.ChapterIV.SmoothCurve

example (S : Data) (hu : ‖S.μ‖ = 1) {q : ℕ} (hq : 0 < q)
    (hp : NormalPower S.smooth S.compact q) (m : ℕ) :
    FiniteType S.center m ↔
      analyticOrderAt (fun z => (S.f : ℂ → ℂ)^[q] z - z) (0 : ℂ) = ↑(m+1) :=
  S.exact_iff_return hq ((S.power_iff hu q).mp hp) m
```

`FrameReturn` suffices for the example above. `QuadraticSuspension` adds the explicit
quadratic with multiplier $-1$ below. For the smooth curve theorem V.3.4,
[the metric example](../Examples/UedaJetMetric.lean) imports `ANNSUedaBridge.JetClassesMetric` directly.

## Construct a suspension and identify its normal line

Use [`suspension_309`](../ANNSUedaBridge/AnnularSuspension.lean) with $|a|>1$,
`AnalyticAt ℂ f 0`, `f 0 = 0` and `deriv f 0 ≠ 0`. It returns `∃ S : Data, Marked S a f`.
The witness specifies the annular ratio, the germ representative, the retraction identity,
both marked loops and transports, vanishing of the first Chern class, the compact leaf and
the range of small collars. The construction only needs the germ and its local inverse.

The additive periods are $1,\tau$ with $\operatorname{Im}\tau>0$ and
$a=\exp(-2\pi i\tau)$. In multiplicative representatives the two charts agree on $B_-$.
On $B_+$ the representative in the other chart is $(\zeta/a,f(w))$.
This convention gives $f$ along the positive $\tau$-loop.

| Given `S : ANNS.ChapterIV.Suspension.Data` | What to use |
| --- | --- |
| Recover the two overlap conditions and the marked holonomies | [`S.annular_charts`](../ANNSUeda/Suspension/AnnularCover.lean) and [`S.holonomy_generators`](../ANNSUeda/Suspension/GeneratorBasis.lean) |
| Compute normal coordinate transitions | [`S.normal_derivative`](../ANNSUeda/Suspension/NormalGauge.lean) differentiates the transverse changes. With unit multiplier, `S.normal_frame_inverse` gives the inverse transition for the frame. |
| Compute $c_1(N)$ | [`S.normal_chern`](../ANNSUeda/Suspension/NormalChern.lean) gives zero without triangulation. `S.normal_degree` takes a triangulation, an order on its vertices and an orientation. |
| Test holomorphic triviality of $N^q$ for $\lvert\mu\rvert=1$ | [`S.power_iff`](../ANNSUeda/Suspension/ExactOrder.lean) gives $N^q\simeq\mathcal O\iff\mu^q=1$. `S.exponent_eq` identifies the order of $N$ with `orderOf S.μ`. |

For two suspensions with the same marked period, [IV.7.1](../ANNSUeda/Suspension/Proposition71.lean)
identifies isomorphisms over the base preserving the foliation with conjugacy of the germs
at the level of existence. For the source `S` and target `T` the equation is
$T.f\circ h=h\circ S.f$. The tube in [IV.7.2](../ANNSUeda/Suspension/Proposition72.lean)
is a biholomorphic germ to the linear model fixing the marked section. It need not respect
the projection or the foliation. For **every nonzero multiplier**, such a tube exists
exactly when the germ is linearizable, or equivalently when the Ueda comparison line
is trivial near the section.

## Two quadratics

**Finite type two.** For $f(w)=-w+bw^2$ and $b\ne0$,
$f^{\circ 2}(w)-w=w^3(-2b^2+b^3w)$.
[`suspension_309_quadratic`](../ANNSUedaBridge/QuadraticSuspension.lean) gives a marked
example with return order three, normal bundle of order two and Ueda type two.
The field `r.normalized` of `r : S.UedaAt 2` provides one smooth strictly plurisubharmonic
function off the curve whose local expression is $|w|^{-4}u$ in a suitable defining function,
where $u$ is smooth, positive and equal to one along the curve.

In general, [`S.exact_iff_return` and `S.infinite_iff_return`](../ANNSUeda/Suspension/ReturnOrder.lean)
use `S.returnOrder q`, the vanishing order of $f^{\circ q}-\mathrm{id}$.
Order $m+1$ gives type $m$. Order `⊤` means that the return is the identity germ and
gives infinite type. In finite type, the order of $\mu$ divides $m$ even if $q$ is a larger
multiple. [`S.ueda_iff_order`](../ANNSUedaBridge/ReturnSuspension.lean) gives the
[V.4.6](UEDA.md) conclusions at the same type, including existence for each exponent
$a>m$ and constancy near the curve for plurisubharmonic germs of growth $o(|w|^{-b})$
with $0<b<m$.

**Class γ.** For $f(w)=e^{2\pi i\theta}w+w^2$, choose
`θ ∈ ANNS.ChapterIII.SmallCycles.universal`. This is a residual uncountable set.
[`Data.quadratic_formal`](../ANNSUedaBridge/FormalModelExample.lean) gives compact leaves
accumulating on the center and an isomorphism of its entire tower of infinitesimal
neighborhoods with the linear model. The normal bundle has infinite order.
There is no holomorphic tube. The comparison line represents a nonidentity element of
the kernel of the map to formal classes in (305), so the formal principle for line bundles fails.

## Fix the degree and the Cremer bound

Suppose a monic polynomial of degree $d\ge2$ fixes zero and has an irrational unit multiplier.
The strong Cremer condition (256) for a single $A>1$ suffices.
[`ANNS.ChapterIV.Suspension.Data.remark_4_7_4_fixed`](../ANNSUedaBridge/FixedCremer.lean)
takes $d$ and $A$ as its first two arguments.

```lean
import ANNSUedaBridge.FixedCremer

open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension

example (d : ℕ) (A : ℝ) {τ μ : ℂ} (hτ : 0 < τ.im) {P : Polynomial ℂ}
    (hp : Normalized P d μ) (hu : ‖μ‖ = 1) (hm : Aperiodic μ)
    (ha : 1 < A) (hc : Cremer d A μ) :
    ∃ S : Data, S.τ = τ ∧ S.μ = μ ∧ (S.f : ℂ → ℂ) = value P ∧ S.FormalExample :=
  Data.remark_4_7_4_fixed d A hτ hp hu hm ha hc
```

[The small cycles example](../Examples/UedaSmallCycles.lean) shows the individual steps.
[III.3.14–15](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=586)
give cycles shrinking to zero with least periods tending to infinity and uncountably many
eligible angles. Irrationality alone suffices for the formal comparison in
[IV.7.3](../ANNSUedaBridge/SchroederPicard.lean). The obstruction to analytic linearization
in this example comes from the small cycles.

## Read the obstruction and the class

For a line on a complex surface, [`Line.JetSection.lemma_6_8`](../ANNSUedaBridge/ObstructionClass.lean)
tests whether a **specified** frame at level $n$ lifts one step. Its obstruction is in
$H^1(C,I^{n+1}/I^{n+2})$. For the Ueda comparison line with prescribed unitary first-order data
on a compact reduced analytic curve in a Hausdorff complex surface, [IV.8.3](../ANNSUedaBridge/JetLiftReduced.lean)
relates triviality at level $n$ to attaining order $n+1$.
Supply `h : interior C = ∅` and `ha : A.Order 1`. For a suspension, use `A := S.scaled`,
`h := S.thin` and `ha := S.scaled_order`.
In (312) the leading term of
$p_{jk}-1$ is $-f_{jk,m+1}w_j^m$ modulo $I^{m+1}$.
For a smooth compact curve and `A.Order (n+1)`, [`System.type_iff_conormal`](../ANNSUedaBridge/FrameDetection.lean)
detects type $n+1$ by a nonzero class in $H^1(C,N^{-(n+1)})$.
For $q>0$ and $\mu^q=1$, [`S.return_obstruction`](../ANNSUedaBridge/FrameReturn.lean) links
this indexing to return order $n+2$.

| [Class IV.8.5](../ANNSUedaBridge/JetClassesSmooth.lean) | [Criterion for (309)](../ANNSUedaBridge/JetClassesSuspension.lean) |
| --- | --- |
| α, finite type | `S.alpha_iff_root` requires a finite-order multiplier and a nonperiodic germ. |
| β, analytic triviality of the comparison | `S.beta_iff_linearizable` tests analytic linearizability. |
| γ, formal triviality with analytic nontriviality | `S.gamma_iff_rotation` tests an irrational unit multiplier and failure of analytic linearization. |

[IV.8.7](../ANNSUedaBridge/FrameEvery.lean) uses the same reduced curve and order-one data.
Under formal triviality of the Ueda line, all finite-jet global functions and units lift to the completion. Even in class γ these lifts exist.
For [V.3.4](../ANNSUedaBridge/JetClassesMetric.lean) supply a smooth compact connected curve,
an order-one system and a smooth semipositive metric on the divisor bundle $[C]$ near $C$.
This gives infinite type and formal triviality. The surface result here does not cover
higher-dimensional hypersurfaces.

For (309), [`S.corollary_3_6`](../ANNSUedaBridge/FlowCorollary.lean) equates linearizability,
smooth semipositivity of $[C]$, a holomorphic tube and a basis of locally pseudoconvex open
neighborhoods. The metric concerns $[C]$ on the ambient surface. Its restriction to $C$ is the
normal line.
