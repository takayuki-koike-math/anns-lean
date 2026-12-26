# From infinite type to a defining function for a reduced curve

[日本語](README.ja.md) · [Paper example](ReducedDefiningFunction.lean) · [ANNS example](ReducedInfiniteType.lean) · [Verification log](verification.log)

These external examples address the **defining-function conclusion** of [ANNS v1.2, Theorem IV.8.15](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=711) (printed page 693, PDF page 711). The lecture considers a rational curve whose only singularity is an ordinary cusp. [Theorem 1.1](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/UedaSupplement/Theorems.lean#L23-L39) of Koike’s [*Ueda-type linearization for singular curves*](https://arxiv.org/abs/2612.09133) gives this conclusion without prescribing the genus or the singularities. The local elliptic fibration is outside the scope of these examples.

Let $C$ be a compact connected reduced analytic curve in a Hausdorff complex surface. Assume that its normal bundle is holomorphically trivial. Infinite type gives a proper surjective holomorphic map $F$ from a neighborhood of $C$ onto the unit disc. The normal class has order one, so [the zero divisor is exactly $C$](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/Main/WeightedPowerMap.lean#L111-L135). The zero set equals $C$ and $(F_p)=I_{C,p}$ at every $p\in C$.

## Two starting points

All four declarations belong to the namespace `SingularCurveExample`.

- [`definingFunction`](ReducedDefiningFunction.lean#L24-L46) takes [`Ueda.Manuscript.InfiniteTypeOfNormal`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/ManuscriptTheoremsAssembly.lean#L20-L29). This means that $\mathcal{O}_X(C)\otimes L^{-1}$ is [trivial on the formal completion](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/UedaTypeLinearization/Formal/ManuscriptFormalCondition.lean#L47-L57) along $C$ for some unitary flat extension $L$ of the normal bundle.
- [`definingFunctionOfOrders`](ReducedInfiniteType.lean#L217-L226) takes [`ANNS.ChapterIV.SmoothCurve.InfiniteType C`](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/ANNSUeda/Order.lean#L91-L99). A system of defining functions must exist at each positive order. The systems may vary with the order. Despite the namespace `SmoothCurve`, smoothness of the curve is unnecessary.

For a fixed system $A$ of order one, [`fixedSystem_iff`](ReducedInfiniteType.lean#L121-L134) identifies the paper’s infinite-type condition with attaining every order while preserving the first jet and the transitions. The proof uses [IV.8.3 for reduced curves](https://github.com/takayuki-koike-math/anns-lean/blob/261e275fb5fe127d4ba31caf71fb818cb1623b88/ANNSUedaBridge/JetLiftReduced.lean#L30-L57) and accounts for the inverse transitions upon dualizing the conormal frame. [`ofOrders`](ReducedInfiniteType.lean#L205-L214) aligns the first jets of the separate systems and derives the paper’s hypothesis.

## Running the examples

Place both files in the same directory and set `D` to its absolute path. Run in the paper’s project using its pinned [Lean 4.37.0-rc1](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/lean-toolchain), [ANNS v0.87.0 and mathlib](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/lake-manifest.json#L1-L30).

```sh
git clone https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves.git
cd ueda-type-linearization-for-singular-curves
git checkout --detach 9e29e4172b6a2d298f1c430183e5362017d9cbe5
lake build UedaSupplement @anns/+ANNSUeda.NormalComparison @anns/+ANNSUedaBridge.JetLiftReduced
D=/absolute/path/to/docs/papers/singular
T=$(mktemp -d)
lake env lean -DwarningAsError=true -R "$D" -o "$T/ReducedDefiningFunction.olean" "$D/ReducedDefiningFunction.lean"
LEAN_PATH="$T:$(lake env printenv LEAN_PATH)" lean -DwarningAsError=true -R "$D" "$D/ReducedInfiniteType.lean"
```

Verification matched all ten package revisions and reused the compiled dependencies. Both public entry modules and the two examples compiled with warnings treated as errors. Kernel replay checked 20 constants in these four modules. The four example declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. All eight [upstream type and axiom checks](https://github.com/takayuki-koike-math/ueda-type-linearization-for-singular-curves/blob/9e29e4172b6a2d298f1c430183e5362017d9cbe5/Verification/Audit.lean) passed.
