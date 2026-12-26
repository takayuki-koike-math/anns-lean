# Ueda theory for smooth curves in complex surfaces

[日本語](UEDA.ja.md) · [Theorem index](THEOREM_INDEX.md) · [Verification](VERIFICATION.md) · [Elliptic suspensions and Ueda type](SUSPENSION.md)

Let $C$ be a smooth compact connected complex curve in a Hausdorff complex surface $X$.
Use [IV.8.13](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=698) for linearization
at infinite type and [V.4.6](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746)
for plurisubharmonic functions at positive finite type.

```lean
import ANNS.Ueda

#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Bundle.theorem_6_15
#check ANNS.ChapterIV.JetTopology.FormalPrinciple.Change.Model.proposition_2_23

#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.corollary_6_14
#check ANNS.ChapterIV.JetTopology.LinearTube.LinearModel.surface_formal_principle
#check ANNS.ChapterIV.SmoothCurve.theorem_8_13
#check ANNS.ChapterV.theorem_4_6
#check ANNS.ChapterV.theorem_4_6_normalized
#check ANNS.ChapterV.theorem_4_6_little_o
```

## IV.6.4–5 · Formal units and Ueda’s invertible sheaf

[IV.2.1, IV.2.4 and IV.2.20–21](JET_LIMIT.md) construct the inverse limit of finite jet sheaves. The example of a line in the plane shows that taking a stalk can fail to preserve it.

[IV.6.4 and IV.2.22](ADIC_GERMS.md) exhibit a formal unit with holomorphic lifts at every finite order that no single germ realizes. [IV.6.5](../Examples/UedaComparison.lean) starts with a line bundle whose restriction to a compact center is unitary flat. Tensoring with the dual of a flat extension gives Ueda’s invertible sheaf. Its class vanishes exactly when the original bundle becomes unitary flat on a smaller neighborhood.

## IV.6.15 · Exceptional sets of strongly 1-convex manifolds

[IV.6.15](FORMAL_PRINCIPLE.md) gives a holomorphic trivialization after shrinking for line bundles formally trivial along the exceptional set, in any dimension. The guide also covers comparison of completions in IV.2.23, the definitions and comparisons in IV.6.1–4, and the coefficient descriptions in degrees zero and one in IV.3.2–3 and IV.3.7.

## IV.3 and IV.6 · The formal principle for line bundles

Consider the zero section $Z$ in the total space of a unitary flat holomorphic line bundle $F$. The **formal principle for line bundles** (FPLB) says that a holomorphic line bundle near $Z$ that is formally trivial along $Z$ becomes holomorphically trivial on a smaller neighborhood.

- [IV.6.14](ELLIPTIC_LINE.md) gives the criterion over an elliptic curve. FPLB holds for $F$ of finite order. For infinite order it holds exactly when $\alpha(F)>0$, where $\alpha$ measures how closely powers of $F$ approach the trivial bundle.
- [IV.3.4 and (288)](JET_SERIES.md) compare the $H^1$ of analytic germs with formal $H^1$. For finite order the restriction is injective with dense proper image. Thus FPLB can hold even when some formal classes have no analytic lift.
- [IV.3.5–6, IV.3.8–9 and (289)](FLAT_BOUNDS.md) use the growth of the best constants in Čech equations to test FPLB over compact connected Riemann surfaces of any genus.

Supply a presentation of $F$ on a finite good cover by planar charts. The elliptic results also take triviality of the canonical bundle as a hypothesis. The index marks these six entries as partial and the guides specify the assumptions on the base, bundle and cover.

## IV.8.13 · Linearization

**The formalization covers the curve case in a surface.** The general statement in the notes
also allows higher-dimensional centers and higher codimension.

Start with a [system of local defining functions](../ANNSUeda/Order.lean) `A` with unitary
locally constant transition factors. Order $m$ means that the discrepancy lies in
$I_C^{m+1}$ at each point of each overlap. Supply `A.Order 1` and `A.Infinite`.
The latter allows a separate refinement at each order, with the first jets and transition factors
fixed. Given the order-one system, [`System.infinite_iff`](../ANNSUeda/GaugeSystem.lean)
converts the intrinsic `InfiniteType C` to this hypothesis.

[`theorem_8_13`](../ANNSUeda/Theorem813.lean) takes one further hypothesis, `Criterion`.
Either the [monodromy](../ANNSUeda/Monodromy.lean) has finite image or the normal class
satisfies the [Diophantine bound](../ANNSUeda/Diophantine.lean) for a
[Euclidean Picard metric](../ANNSUeda/PicardMetric.lean). It gives linear defining functions
on a refinement and a [foliation](../ANNSUeda/Foliation.lean) with $C$ as a leaf.
With torsion normal bundle, use `torsion_criterion` as follows.

```lean
import ANNSUeda.Theorem813

open ANNS.ChapterIV.SmoothCurve
open scoped Topology Manifold ContDiff

example {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] [T2Space X] {C : Set X}
    (hs : Smooth C) (hc : IsCompact C) (hk : IsConnected C)
    {J : Type} {Ω : Set X} {A : System C J Ω}
    (ha : A.Order 1) (hi : A.Infinite) (ht : Torsion hs hc) :
    A.Linearizes :=
  (theorem_8_13 hs hc hk ha hi (torsion_criterion hs hc hk ha ht)).1
```

## V.4.6 · Existence and constancy

Over a curve, the [section at infinity of the affine line bundle in V.4.10](JETS_AND_AFFINE.md#affine) has Ueda type one. Use `Ruled.affine_and_ueda` for the conclusions of V.4.6 and V.4.10 with a common radius.

[`FiniteType C m`](../ANNSUeda/Order.lean) means $m>0$ and the curve admits a system
of order $m$ but none of order $m+1$. [`theorem_4_6`](../ANNSUedaBridge/Theorem46.lean)
supplies a [radius](../ANNSUeda/ChapterV/MetricRadius.lean) $r$ locally given by the
modulus of a defining equation times a positive smooth factor.

* For each $a>m$ there is a smooth strictly plurisubharmonic function on a punctured
  neighborhood of $C$ bounded above and below by positive multiples of $r^{-a}$.
  These bounds control the end approaching $C$. They give no boundary condition at the
  outer edge of the neighborhood.
* For some $0<b<m$, suppose a plurisubharmonic germ $u$ satisfies $u=o(r^{-b})$ as one
  approaches $C$. Then $u$ is a single constant on a smaller punctured neighborhood.
  [`theorem_4_6_little_o`](../ANNSUedaBridge/LittleO.lean) accepts mathlib's `=o`
  directly, and `theorem_4_6_extended` accepts values in `WithBot ℝ` under a two-sided bound.

At $a=2m$, [`theorem_4_6_normalized`](../ANNSUedaBridge/Theorem46.lean) gives the
**same** function $\varphi$ with positive definite Levi form and local expression
$\varphi=|w|^{-2m}h$. Here $w$ is a chosen local equation and $h$ extends smoothly and
positively across $C$ with $h|_C=1$. See the
[definitions of `Strong` and `NormalizedAt`](../ANNSUeda/ChapterV/SurfaceGrowth.lean).

```lean
import ANNSUedaBridge.LittleO

open ANNS.ChapterIV.SmoothCurve ANNS.ChapterV
open scoped Topology Manifold ContDiff

example {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {m : ℕ}
    (hs : Smooth C) (hc : IsCompact C) (hk : IsConnected C) (hf : FiniteType C m) :
    ∃ (V : Set X) (φ : X → ℝ), IsOpen V ∧ C ⊆ V ∧ Strong (V \ C) φ ∧ NormalizedAt C m φ :=
  theorem_4_6_normalized hs hc hk hf
```

IV.8.13 and V.4.6 require only their stated geometric and analytic hypotheses. The [assumptions register](ASSUMPTIONS.md) describes
external inputs elsewhere in the project. Lean checks the formal statements. Their
correspondence to the notes is a separate question.

[Provenance and dependencies](UEDA_SOURCES.md)
