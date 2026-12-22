# III.2.100　特異解析集合への制限

ANNS v1.2, pp.455–456。正則写像への引き戻しは `ComplexGeometry.Atlas.Potential.remark_2_100` を参照してください。ここでは純次元の解析集合を扱います。台を含む多様体の各純次元成分で考えます。

## 使い始めるには

```lean
import ANNS.ChapterIII.InducedRestriction

open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration
#check Source.Direct.remark_2_100
#check Source.Direct.restriction_2_100_full
#check Source.Direct.regular_2_100
#check ANNS.ChapterIII.RegularIntegration.Param.inducedL1_iff
```

* `Source.Direct.remark_2_100` は純 n 次元の座標成分、解析集合 A の純次元 p（1 ≤ p ≤ n）、正閉 (1,1) カレント B の局所ポテンシャルに関する `AdmissibleAlong` から、III.2.96 の積分カレントと制限を同時に得ます。試験切断の中心とコンパクト消尽は標準のものを使います。
* この `∃!` は A の積分カレントについての一意性です。制限は各ポテンシャル領域を縮めた局所カレントの族として表しています。異なるポテンシャルや異なる座標に対する一意性は、任意の共通部分上での引き戻しとの等式 `CompatiblePatches` で表します。
* `restriction_2_100_full` では利用者の積分カレント、中心と消尽を選べます。各局所表示について閉性・正値性・実性・双次数、誘導体積での可積分性、正則部分での通常の制限との一致をまとめて返します。最小の利用例は [Examples/InducedRestriction.lean](../Examples/InducedRestriction.lean) にあります。

## 原文の仮定を確認する

`Source.Direct.AdmissibleAlong` は一組の局所ポテンシャルの各中心で、近傍上の可積分性を要求します。`admissibleAlong_iff` により同じ B の他の表示を選べます。`Source.Direct.IntegrableAlong` は被約解析部分空間の正則部分そのものをパラメータ空間として使います。固有な滑らかなモデルの存在は要求しません。

`RegularIntegration.Param.inducedL1_iff` で可積分性を展開できます。正則部分上でコンパクト台をもつ可算局所有限な分割を一つ選び、各チャートでヤコビアン J を掛けた局所可積分性とほとんど至る所の有限性を課します。さらに、周囲の多様体のコンパクト集合ごとに、分割の重みを掛けた |u| J の積分の和が有限であることを要求します。コンパクト集合は特異点を通って構いません。この和が正則部分に誘導された体積に対する絶対値の積分です。重みなしの体積の有限性は `Param.finite_volume` がトレース形式から導きます。

## 証明の追跡

1. `RegularIntegration.Param.series_integral` が III.2.96 の式 (172) と正則部分の積分片を照合します。`Restriction.Series.isCurrent` と `weighted` は絶対収束を使って u を掛けたカレントを作ります。
2. `RegularIntegration.Param.InducedL1.convergence` は各コンパクト集合で、滑らかな多重劣調和関数の減少近似に対する差の絶対値の積分の和が 0 に収束することを示します。`Series.weighted_limit` と `Source.Direct.IsWedge.smooth_limit` は重み付きカレントと複素 Hessian の弱収束を与えます。
3. 部分積分には積分カレント全体の閉性を使います。個々の積分片に閉性を仮定しません。`Series.wedge_positive` と `Series.shift` が正値性と多重調和な差への不変性を与え、`Source.Direct.global_compatibility` が異なる座標での一致を示します。
4. `regular_2_100` は正則点の近くで正の分割関数を一つ選び、その台を使って固有な局所パラメータ表示を得ます。包含の茎の全射性から Gram 行列式が正となるので、通常のポテンシャルの引き戻しが定義できます。実座標と複素座標の積分規約により評価式には 2^p が現れます。
5. 以前の `Source.AdmissibleAlong` と `Source.restriction_2_100` は滑らかな固有モデルを使う版です。有限個の積分片に対する既存の結果は `Source.Direct.of_finite` と `agree_finite` で比較できます。

[De3, §2.A, Proposition (2.1)] は原文が局所有界の場合に挙げる参考文献です。上の構成に Bedford–Taylor の定理や解消定理の外部仮定は使いません。
