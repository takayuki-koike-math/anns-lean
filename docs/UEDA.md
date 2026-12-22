# Ueda theory for smooth curves in complex surfaces

[日本語](UEDA.ja.md) · [Theorem index](THEOREM_INDEX.md) · [Verification](VERIFICATION.md)

Let $C$ be a smooth compact connected complex curve in a Hausdorff complex surface $X$.
Use [IV.8.13](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=698) for linearization
at infinite type and [V.4.6](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746)
for plurisubharmonic functions at positive finite type.

```lean
import ANNS.Ueda

#check ANNS.ChapterIV.SmoothCurve.theorem_8_13
#check ANNS.ChapterV.theorem_4_6
#check ANNS.ChapterV.theorem_4_6_normalized
#check ANNS.ChapterV.theorem_4_6_little_o
```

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

Both results use their stated geometric or analytic hypotheses. Neither requires a separate
external theorem as an argument. The [assumptions register](ASSUMPTIONS.md) describes
external inputs elsewhere in the project. Lean checks the formal statements. Their
correspondence to the notes is a separate question.

[Provenance and dependencies](UEDA_SOURCES.md)
