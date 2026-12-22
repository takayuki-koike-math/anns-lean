# III.2.72　同じ固有改変の局所有限な分解と、有向な開被覆での貼り合わせ

[III.2.72 の適用範囲](RESOLUTION.ja.md) · [仮定と検証](ASSUMPTIONS.ja.md#desingularization-tower)

```lean
import ANNS.ChapterIII.LocalResolutionFactors
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
#check factored_iff
#check smoothing_iff
#check Desingularization.on_open
#check of_finite
#check ModificationByCenters.compose
#check Compatible.smoothing
#check Compatible.finite_smoothing
```

ANNS v1.2 p.442。出発点となる被約複素空間を R、固有改変を π とします。原文の意味に合わせ、π を一つ固定して相対コンパクト開集合の上で制限して考えます。

* [`OnOpens`](../ANNS/ChapterIII/LocalBlowOpens.lean) は各相対コンパクト開集合に対し、π の引き戻しが有限段のブローアップの合成になるという条件です。[別の表し方](../ANNS/ChapterIII/LocalBlowFactor.lean) の `Factored` は各コンパクト部分に対して段数の共通上界を求めます。`factored_iff` は指定した閉集合の外が滑らかな場合、指定集合上の固有改変に対してこの二つを同値にします。特異集合を指定した場合は `smoothing_iff` が使えます。
* `Smoothing` は解消後が非特異であることまで、`Desingularization` はさらに特異集合の全逆像の単純正規交差性まで含みます。`of_finite` により [特異集合コンパクト版](SAMUEL_COMPACT_RESOLUTION.ja.md) や [任意のコンパクト集合の近傍での有限解消](COMPACT_PART_RESOLUTION.ja.md) から後者を得ます。[全空間で共通の自然数順](NATURAL_TOWER_COUNTEREXAMPLE.ja.md) は条件に含めません。
* [合成](../ANNS/ChapterIII/LocalBlowComposition.lean) より、この意味での改変を前置できます。[貼り合わせ](../ANNS/ChapterIII/LocalBlowSmooth.lean) には空でない開被覆を用い、任意の二つの部分をともに含む第三の部分があり、そこでの改変を制限して元の二つを得ることを仮定します。各部分で非特異化が与えられると、全体で一つの非特異化が得られます。各部分が有限列の場合も含みます。別々の有限解消を選んだだけではこの両立性は保証されません。

[利用例](../Examples/LocalResolutionFactors.lean) と [依存検査](../Verification/LocalResolutionFactorsAudit.lean) を収録しています。
