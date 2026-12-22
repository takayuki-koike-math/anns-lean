# III.2.72　変換後の次元列と小行列式の条件

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelThresholdComparison
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
#check passage_at
#check controlled_at
#check Columns.bound
#check Columns.order
#check Threshold.origin
#check Square.entry_bound
#check Square.remainder_bound
#check Square.decompose
#check Passage.columns
#check Passage.minimum
```

ANNS v1.2 p.442 の注意 III.2.72。[狭義変換の飽和](SAMUEL_EXTREMA.ja.md) から、ジェットにおけるイデアルの像の次元列を比較するための茎の条件へ移ります。

* [ブローアップ列の終点](../ANNS/ChapterIII/SamuelLogAt.lean) で例外因子の局所生成元 ε を選ぶと、微分の持ち上げ、飽和、例外集合の外での同型をまとめた `Passage` が得られます。
* [小行列式の条件](../ANNS/ChapterIII/SamuelThresholdBasic.lean) `Threshold` は、次数ごとの所定の量と各列の重みに従って ε の冪で割り切れることを要求します。[元の茎での評価](../ANNS/ChapterIII/SamuelThresholdPrefix.lean) の後、[正方行列の成分](../ANNS/ChapterIII/SamuelCramerSquare.lean) と[余り](../ANNS/ChapterIII/SamuelCramerRemainder.lean) を評価できます。
* [変換後の下界](../ANNS/ChapterIII/SamuelDivideCompare.lean) は `Passage`、`Threshold`、元の次元列の辞書式下界、有限の範囲で比較できる条件 `Window`、単項式順序の下で成り立ちます。小行列式の条件を各点で満たす中心の構成や一般の解消はここでは結論していません。

[利用例](../Examples/SamuelThresholdComparison.lean) と [依存検査](../Verification/SamuelThresholdComparisonAudit.lean) を収めました。
