# III.2.72　埋め込み次元と狭義変換

[III.2.72 の適用範囲と旧版からの移行](RESOLUTION.ja.md)

```lean
import ANNS.ChapterIII.EmbeddingDimensionDescent
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution
#check Marked.EmbeddingAtMost.iff_presentation
#check Marked.EmbeddingAtMost.open_set
#check Marked.EmbeddingAtMost.compact
#check Marked.large_charts
#check Marked.FiniteIdeal.proper_high
#check Marked.TopCover.start
#check Marked.TopCover.blow
```

ANNS v1.2 p.442 の注意 III.2.72 で、被約複素空間の特異点の埋め込み次元を下げるための一段を扱います。特異集合はコンパクトとします。局所的に超曲面である場合の [有限解消](../Examples/LocalHypersurfaces.lean) とは別に、高余次元でも使える補題です。

1. [一次の方程式を取り除く操作](../ANNS/ChapterIII/MarkedEmbeddingSizeCut.lean) から [埋め込み次元の上半連続性](../ANNS/ChapterIII/MarkedEmbeddingBoundedCut.lean) を導きます。[特異集合上の上界](../ANNS/ChapterIII/MarkedEmbeddingBoundedLarge.lean) を n + 1 とすると、n を超える特異点の集合 `large T n` はコンパクトです。
2. [局所表示の選択](../ANNS/ChapterIII/MarkedPureChartsLarge.lean) により、周囲の次元が n + 1 で、最高次元の特異点の逆像が位数 2 以上の集合に対応する表示を同時に取れます。
3. [狭義変換の位数評価](../ANNS/ChapterIII/MarkedStrictReducedOrder.lean) と [中心の降下](../ANNS/ChapterIII/MarkedTopCoverStage.lean) を用い、[一段のブローアップ](../ANNS/ChapterIII/MarkedTopCoverBlow.lean) の後もこの表示を保ちます。中心が位数 2 以上の集合に含まれ、局所表示の比較に対し不変であることを用います。

この一段の結果だけでは、有限回で埋め込み次元が下がることは従いません。埋め込み次元の帰納とジェットの比較を組み合わせた[特異集合がコンパクトな場合の証明](SAMUEL_COMPACT_RESOLUTION.ja.md)を参照してください。[用例](../Examples/EmbeddingDimensionDescent.lean) と [依存検査](../Verification/EmbeddingDimensionDescentAudit.lean) を収めました。
