# III.2.72　次元列の改善と微分小行列式イデアルの層化

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.SamuelMinorSheaf
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
#check Passage.recover
#check Passage.improve
#check Threshold.base_iff
#check Axes.minors_span
#check Axes.intrinsic
#check minorIdeal_map
#check minorSheaf_coherent
#check minorSheaf_at
#check minorSheaf_pull
#check minorSheaf_kept
```

ANNS v1.2 p.442 の注意 III.2.72。[狭義変換での辞書式下界](SAMUEL_THRESHOLD_COMPARISON.ja.md) に次の二段階を加えました。

* [行列式の展開](../ANNS/ChapterIII/SamuelExpandTotal.lean) と[正規化した列による復元](../ANNS/ChapterIII/SamuelRecoverMinor.lean) を使い、指定した有限範囲で変換後も次元列が下界に一致すれば、極大イデアルを使った小行列式条件が成り立つことを示します。[厳密な改善](../ANNS/ChapterIII/SamuelRecoverImprove.lean) では、元の下界、変換に伴う割り切り条件と `Window` を仮定し、極大イデアルについての条件が成り立たない点で次元列の辞書式改善を得ます。
* [有限生成](../ANNS/ChapterIII/SamuelGenerateIdeal.lean) と[座標からの独立性](../ANNS/ChapterIII/SamuelChangeIdeal.lean) により、各微分の次数と総次数を制限した小行列式イデアルを複素多様体上で[連接イデアル層](../ANNS/ChapterIII/SamuelSheafCanonical.lean) にします。茎での記述、開埋め込みへの引き戻し、元のイデアルを保つ局所対称性との両立を含みます。

[利用例](../Examples/SamuelMinorSheaf.lean) と [依存検査](../Verification/SamuelMinorSheafAudit.lean) を収めました。この層を用いた[特異集合がコンパクトな場合の有限解消](SAMUEL_COMPACT_RESOLUTION.ja.md)に進みます。
