# Lean examples using companion repositories

[日本語](PAPER_EXAMPLES.ja.md) · [ANNS Lean](../README.md)

Each example combines public code from one paper with the indicated version of ANNS. Follow the instructions for that example in a separate workspace. The ANNS library has no dependency on these companion projects. The examples are counted separately from the main catalog.

<a id="singular"></a>
## A holomorphic defining function for a reduced curve · IV.8.15

Lean supplement used here · T. Koike, [*Ueda-type linearization for singular curves*](https://arxiv.org/abs/2612.09133).

Apply Theorem 1.1 to a compact connected reduced curve in a complex surface, assuming infinite Ueda type and trivial normal bundle. The example gives the holomorphic defining function in IV.8.15. It does not establish the elliptic fibration.

[Hypotheses and setup](papers/singular/README.md) · [Example](papers/singular/ReducedInfiniteType.lean) · [Notes p. 693](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=711)

Paper declaration [`UedaSupplement.theorem_1_1`](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/UedaSupplement/Theorems.lean#L23-L39)  
Example `SingularCurveExample.definingFunctionOfOrders`  
[ueda-type-linearization-for-singular-curves @ 9e29e417](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/tree/9e29e4172b6a2d298f1c430183e5362017d9cbe5) · ANNS @ 261e275f (paper pin)

<a id="divisor"></a>
## Finite Ueda type and the growth threshold · An application of V.4.6

Lean supplement used here · T. Koike & M. Takakura, [*Pseudoconvexity and Pseudoconcavity of Divisor Neighborhoods and Ueda Theory*](https://arxiv.org/abs/2612.26812).

Let a smooth compact connected curve in a complex surface have a Kähler neighborhood, unitary flat normal bundle and finite Ueda type m. Theorem 1.3 (2) gives m as the infimum of growth exponents of smooth strictly plurisubharmonic functions on a punctured neighborhood tending to +∞ along the curve.

[Hypotheses and setup](papers/divisor/README.md) · [Example](papers/divisor/FiniteGrowthExample.lean) · [Notes p. 728](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=746)

Paper declaration [`DivisorNeighborhoods.VersionSeven.theorem_1_3_2_normal`](https://github.com/takayuki-koike-math/divisor-neighborhoods/blob/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a/Bridges/FiniteGrowth.lean#L139-L155)  
Example `DivisorNeighborhoods.VersionSeven.Examples.finiteGrowthThreshold`  
[divisor-neighborhoods @ a7fd736c](https://github.com/takayuki-koike-math/divisor-neighborhoods/tree/a7fd736c3e1c14cc0ebc7c4c16f15d41d85a5a1a) · ANNS v0.89.0

<a id="nine"></a>
## Nine blowups along a smooth plane cubic · Chapter V §6.3

Source · [Chen–Filip–Sun–Tosatti–Zhang · Corollary 1.2](https://arxiv.org/pdf/2609.26716v1#page=2)

Lean supplement used here · T. Koike & M. Takakura, [*Ueda-type linearization of global complete intersections in compact Kähler manifolds*](https://arxiv.org/abs/2612.34962).

Start with any smooth plane cubic. At each step blow up an arbitrary point on the current curve and take its strict transform. After nine steps, allowing infinitely near points, the Koike–Takakura code gives semipositivity of the anticanonical bundle.

[Hypotheses and setup](papers/nine/README.md) · [Example](papers/nine/NinePoint.lean) · [Notes p. 752](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=770)

Paper declaration [`KT3.CI.DP.Flag.metric_of_flag`](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/blob/385ebde59ad3ff9e07451fd3d161b7154105a7a5/lean/DPApplication.lean#L62-L74)  
Example `ANNSExamples.Nine.nine_point_semipositive`  
[ueda-global-complete-intersections @ 385ebde5](https://github.com/takayuki-koike-math/ueda-global-complete-intersections/tree/385ebde59ad3ff9e07451fd3d161b7154105a7a5) · ANNS @ db020a5a (paper pin), also checked with v0.89.0
